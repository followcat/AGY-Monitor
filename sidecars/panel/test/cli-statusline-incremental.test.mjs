import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  readLocalCliRunningSummaries,
  readLocalSqliteTrajectory,
  readLocalSummaryIndex,
} from '../backend/cli-sqlite-reader.mjs';
import { computeStepCost, createStepModelResolver } from '../backend/model-pricing.mjs';
import { roundMetric } from '../backend/config.mjs';
import {
  buildMergedCliCapsuleContext,
  resolveCliLocalSessionMetrics,
} from '../cli-statusline.mjs';
import {
  extractModelSteps,
  speedMetric,
  summarizeSpeed,
  summarizeTtft,
} from '../trajectory-metrics.mjs';
import { findRecentStepTokPerSec } from '../shared/telemetry-display-rules.mjs';

const { DatabaseSync } = process.getBuiltinModule('node:sqlite');

function encodeVarint(val) {
  let v = BigInt(val);
  if (v < 0n) v = BigInt.asUintN(64, v);
  const out = [];
  while (v >= 0x80n) {
    out.push(Number((v & 0x7fn) | 0x80n));
    v >>= 7n;
  }
  out.push(Number(v));
  return Buffer.from(out);
}

function encodeFieldVarint(fieldNo, val) {
  return Buffer.concat([encodeVarint((fieldNo << 3) | 0), encodeVarint(val)]);
}

function encodeFieldBytes(fieldNo, bufOrStr) {
  const b = Buffer.isBuffer(bufOrStr) ? bufOrStr : Buffer.from(String(bufOrStr), 'utf8');
  return Buffer.concat([encodeVarint((fieldNo << 3) | 2), encodeVarint(b.length), b]);
}

function encodeTimestamp(sec, nanos = 0) {
  return Buffer.concat([
    encodeFieldVarint(1, sec),
    ...(nanos ? [encodeFieldVarint(2, nanos)] : []),
  ]);
}

function encodeDuration(sec, nanos = 0) {
  return Buffer.concat([
    ...(sec ? [encodeFieldVarint(1, sec)] : []),
    ...(nanos ? [encodeFieldVarint(2, nanos)] : []),
  ]);
}

function encodeStepMeta({
  createdSec,
  finishedSec,
  stepIndex,
  modelEnumInt = 1535,
  inputTokens = 0,
  cacheReadTokens = 0,
  outputTokens = 0,
  includeUsage = true,
}) {
  const parts = [encodeFieldBytes(1, encodeTimestamp(createdSec))];
  if (finishedSec) {
    parts.push(encodeFieldBytes(7, encodeTimestamp(finishedSec)));
    parts.push(encodeFieldBytes(8, encodeTimestamp(finishedSec)));
  }
  if (includeUsage) {
    const muParts = [];
    if (modelEnumInt) muParts.push(encodeFieldVarint(1, modelEnumInt));
    if (inputTokens) muParts.push(encodeFieldVarint(2, inputTokens));
    if (outputTokens) muParts.push(encodeFieldVarint(3, outputTokens));
    if (cacheReadTokens) muParts.push(encodeFieldVarint(5, cacheReadTokens));
    muParts.push(encodeFieldVarint(6, 24)); // API_PROVIDER_GOOGLE_GEMINI
    parts.push(encodeFieldBytes(9, Buffer.concat(muParts)));
  }
  parts.push(encodeFieldBytes(20, encodeFieldVarint(2, stepIndex)));
  return Buffer.concat(parts);
}

function encodeGenMeta({
  stepIndices,
  modelEnumInt = 1535,
  ttftSec = 1,
  ttftNanos = 0,
  maxContextTokens = 512000,
  estimatedTokensUsed = 0,
  retryError = '',
}) {
  const chatParts = [];
  if (modelEnumInt) chatParts.push(encodeFieldVarint(3, modelEnumInt));
  if (maxContextTokens > 0 || estimatedTokensUsed > 0) {
    const ctxParts = [];
    if (estimatedTokensUsed > 0) ctxParts.push(encodeFieldVarint(1, estimatedTokensUsed));
    if (maxContextTokens > 0) ctxParts.push(encodeFieldVarint(4, maxContextTokens));
    chatParts.push(encodeFieldBytes(9, encodeFieldBytes(10, Buffer.concat(ctxParts))));
  }
  if (ttftSec > 0 || ttftNanos > 0) {
    chatParts.push(encodeFieldBytes(11, encodeDuration(ttftSec, ttftNanos)));
  }
  if (retryError) {
    const ri = Buffer.concat([
      encodeFieldBytes(3, retryError),
      encodeFieldBytes(7, encodeDuration(2, 0)),
    ]);
    chatParts.push(encodeFieldBytes(17, ri));
  }
  const parts = [];
  for (const sIdx of stepIndices) {
    parts.push(encodeFieldVarint(2, sIdx));
  }
  parts.push(encodeFieldBytes(1, Buffer.concat(chatParts)));
  return Buffer.concat(parts);
}

function encodeErrorStepPayload(shortError, errorCode = 503) {
  const errDetail = Buffer.concat([
    encodeFieldBytes(2, shortError),
    encodeFieldVarint(7, errorCode),
  ]);
  const em = Buffer.concat([encodeFieldBytes(3, errDetail), encodeFieldVarint(5, 1)]);
  return encodeFieldBytes(24, em);
}

function computeFullScanReference(dbPath, cid) {
  const traj = readLocalSqliteTrajectory(dbPath, { cascadeId: cid, isRunning: true });
  assert.ok(traj && Array.isArray(traj.steps) && traj.steps.length > 0);
  const steps = extractModelSteps(traj.steps, traj.generatorMetadata || []);
  const resolveStepModel = createStepModelResolver(new Map());
  let totalInput = 0;
  let totalCache = 0;
  let totalOutput = 0;
  let sessionCost = 0;
  let hasPriced = false;
  let sessionAnomalyCount = 0;
  let latestCacheHitPct = null;
  let latestContext = 0;
  let latestLimit = 0;
  let hasReportedLimit = false;
  let latestTtft = null;

  for (const step of steps) {
    const inTok = Math.max(0, Number(step.inputTokens || 0));
    const cacheTok = Math.max(0, Number(step.cacheReadTokens || 0));
    const outTok = Math.max(0, Number(step.outputTokens || 0));
    const promptTok = inTok + cacheTok;
    totalInput += inTok;
    totalCache += cacheTok;
    totalOutput += outTok;
    if (step.anomaly && Number(step.anomaly.count) > 0) {
      sessionAnomalyCount += Number(step.anomaly.count);
    }
    const info = resolveStepModel(step);
    const usd = computeStepCost(step, info?.pricing || null);
    if (usd !== null && Number.isFinite(usd)) {
      sessionCost += usd;
      hasPriced = true;
    }
    if (promptTok > 0) {
      latestCacheHitPct = +((cacheTok / promptTok) * 100).toFixed(1);
    }
    if (step.isCompactionStep) {
      if (Number(step.estimatedContextTokens || 0) > 0) {
        latestContext = Number(step.estimatedContextTokens);
      }
    } else if (promptTok > 0) {
      latestContext = promptTok + outTok;
    } else if (Number(step.estimatedContextTokens || 0) > 0) {
      latestContext = Number(step.estimatedContextTokens);
    }
    if (Number(step.reportedContextLimitTokens || 0) > 0) {
      latestLimit = Number(step.reportedContextLimitTokens);
      hasReportedLimit = true;
    } else if (!step.isCompactionStep && !hasReportedLimit && Number(step.maxContextBudgetTokens || 0) > 0) {
      latestLimit = Number(step.maxContextBudgetTokens);
    }
    if (!step.isCompactionStep && Number.isFinite(step.ttftSec) && step.ttftSec >= 0) {
      latestTtft = step.ttftSec;
    }
  }

  const latestIdx = steps.findLastIndex((s) => !s.isCompactionStep);
  const tps = roundMetric(findRecentStepTokPerSec(steps, (s) => speedMetric(s).value, latestIdx));
  const speedSum = summarizeSpeed(steps);
  const ttftSum = summarizeTtft(steps);
  const totalPrompt = totalInput + totalCache;
  const sessionCacheHitPct =
    totalPrompt > 0 ? +((totalCache / totalPrompt) * 100).toFixed(1) : null;
  const usedPct =
    latestLimit > 0 && latestContext > 0
      ? Math.min(100, +((latestContext / latestLimit) * 100).toFixed(1))
      : null;

  return {
    stepCount: steps.length,
    tps,
    avgTps: speedSum?.avgTokPerSec != null ? +speedSum.avgTokPerSec.toFixed(1) : null,
    ttft: latestTtft ?? ttftSum?.avgSec ?? null,
    sessionCost: hasPriced ? sessionCost : null,
    cacheHitPct: latestCacheHitPct ?? sessionCacheHitPct,
    sessionTokens: totalInput + totalCache + totalOutput,
    sessionAnomalyCount,
    usedPct,
  };
}

function createConvDb(dbPath, cid) {
  const db = new DatabaseSync(dbPath);
  db.exec(`
    PRAGMA journal_mode = WAL;
    CREATE TABLE trajectory_meta (trajectory_id TEXT PRIMARY KEY, cascade_id TEXT, trajectory_type INTEGER, source INTEGER);
    CREATE TABLE steps (idx INTEGER PRIMARY KEY, step_type INTEGER, status INTEGER, metadata BLOB, step_payload BLOB);
    CREATE TABLE gen_metadata (idx INTEGER PRIMARY KEY, data BLOB);
  `);
  db.prepare('INSERT INTO trajectory_meta VALUES (?, ?, 0, 0)').run(cid, cid);
  return db;
}

function assertMatchesReference(actual, ref, label) {
  assert.equal(actual.found, true, `${label}: found`);
  assert.equal(actual.stepCount, ref.stepCount, `${label}: stepCount`);
  assert.equal(actual.tps, ref.tps, `${label}: tps`);
  assert.equal(actual.avgTps, ref.avgTps, `${label}: avgTps`);
  assert.equal(actual.ttft, ref.ttft, `${label}: ttft`);
  assert.equal(actual.cacheHitPct, ref.cacheHitPct, `${label}: cacheHitPct`);
  assert.equal(actual.sessionTokens, ref.sessionTokens, `${label}: sessionTokens`);
  assert.equal(actual.sessionAnomalyCount, ref.sessionAnomalyCount, `${label}: sessionAnomalyCount`);
  assert.equal(actual.usedPct, ref.usedPct, `${label}: usedPct`);
  assert.ok(
    Math.abs((actual.sessionCost ?? 0) - (ref.sessionCost ?? 0)) < 1e-9,
    `${label}: sessionCost diff ${actual.sessionCost} vs ${ref.sessionCost}`
  );
}

test('CLI statusline incremental SQLite accumulator matches full scan across WAL growth, daemon steps, held bursts, compaction donors, and DB rewind', (t) => {
  const tempRoot = mkdtempSync(join(tmpdir(), 'agy-sl-inc-'));
  const prevDataDir = process.env.USAGE_MONITOR_DATA_DIR;
  t.after(() => {
    if (prevDataDir === undefined) delete process.env.USAGE_MONITOR_DATA_DIR;
    else process.env.USAGE_MONITOR_DATA_DIR = prevDataDir;
    rmSync(tempRoot, { recursive: true, force: true });
  });

  const cliRoot = join(tempRoot, 'antigravity-cli');
  const convDir = join(cliRoot, 'conversations');
  const dataDir = join(tempRoot, 'data');
  mkdirSync(convDir, { recursive: true });
  mkdirSync(dataDir, { recursive: true });
  process.env.USAGE_MONITOR_DATA_DIR = dataDir;

  const cid = '11111111-2222-4333-8444-555555555555';
  const dbPath = join(convDir, `${cid}.db`);
  const db = createConvDb(dbPath, cid);

  let stepIdx = 0;
  let genIdx = 0;
  let ts = 1796000000;
  const insertStep = db.prepare(
    'INSERT INTO steps (idx, step_type, status, metadata, step_payload) VALUES (?, ?, ?, ?, ?)'
  );
  const insertGen = db.prepare('INSERT INTO gen_metadata (idx, data) VALUES (?, ?)');

  // Step 0: user input
  insertStep.run(stepIdx++, 14, 3, encodeStepMeta({ createdSec: ts, stepIndex: 0, includeUsage: false }), null);
  ts += 1;

  // Populate 45 diverse steps: regular model steps, a historical long-running daemon tool step (status=2),
  // a checkpoint compaction step with unknown model (needs donor inference), an ERROR_MESSAGE step, and a relative held-burst outlier
  for (let i = 0; i < 36; i += 1) {
    if (i === 8) {
      // Historical long-running daemon tool step (status=2 RUNNING) must NOT block settling subsequent steps
      insertStep.run(
        stepIdx,
        132,
        2,
        encodeStepMeta({ createdSec: ts, stepIndex: stepIdx, includeUsage: false }),
        null
      );
      stepIdx += 1;
      ts += 2;
    }
    if (i === 14) {
      // Compaction checkpoint without explicit model (inferred from preceding explicit donor)
      insertStep.run(
        stepIdx,
        23,
        3,
        encodeStepMeta({
          createdSec: ts,
          finishedSec: ts + 3,
          stepIndex: stepIdx,
          modelEnumInt: 0,
          inputTokens: 4000,
          cacheReadTokens: 16000,
          outputTokens: 600,
        }),
        null
      );
      insertGen.run(
        genIdx++,
        encodeGenMeta({
          stepIndices: [stepIdx],
          modelEnumInt: 0,
          ttftSec: 1,
          maxContextTokens: 512000,
          estimatedTokensUsed: 30000,
        })
      );
      stepIdx += 1;
      ts += 5;
    }
    if (i === 20) {
      // Preceding ERROR_MESSAGE step attached to the next model step
      insertStep.run(
        stepIdx,
        17,
        3,
        encodeStepMeta({ createdSec: ts, stepIndex: stepIdx, includeUsage: false }),
        encodeErrorStepPayload('503 UNAVAILABLE upstream overloaded', 503)
      );
      stepIdx += 1;
      ts += 2;
    }
    const isHeldBurst = i === 18;
    const durationSec = isHeldBurst ? 11 : 6;
    const ttftSec = isHeldBurst ? 10 : 1; // held burst: decode=1s, ttft=10s > 4*1s, output=900 -> 900 tok/s (>3x 100 tok/s baseline)
    const outTok = isHeldBurst ? 900 : 500 + (i % 5) * 20;
    insertStep.run(
      stepIdx,
      15,
      3,
      encodeStepMeta({
        createdSec: ts,
        finishedSec: ts + durationSec,
        stepIndex: stepIdx,
        modelEnumInt: 1535,
        inputTokens: 2000 + i * 100,
        cacheReadTokens: 50000 + i * 500,
        outputTokens: outTok,
      }),
      null
    );
    insertGen.run(
      genIdx++,
      encodeGenMeta({
        stepIndices: [stepIdx],
        modelEnumInt: 1535,
        ttftSec,
        maxContextTokens: 512000,
        estimatedTokensUsed: 52000 + i * 600,
        retryError: i === 25 ? '429 RESOURCE_EXHAUSTED quota reached' : '',
      })
    );
    stepIdx += 1;
    ts += durationSec + 2;
  }
  db.close();

  // 1. Initial call settles the historical prefix and matches full scan identically
  const firstMetrics = resolveCliLocalSessionMetrics({
    cliRoot,
    stdinData: { conversation_id: cid, agent_state: 'running' },
  });
  const ref1 = computeFullScanReference(dbPath, cid);
  assertMatchesReference(firstMetrics, ref1, 'initial pass');

  const memoFile = join(dataDir, 'cli-statusline-traj-memo.json');
  const memo1 = JSON.parse(readFileSync(memoFile, 'utf8'));
  assert.equal(memo1.version, 3);
  assert.equal(memo1.sessions[cid].acc.complete, true);
  assert.ok(
    memo1.sessions[cid].acc.settledStepIdx > 10,
    `expected settled watermark past historical daemon step, got ${memo1.sessions[cid].acc.settledStepIdx}`
  );
  const settledAfterPass1 = memo1.sessions[cid].acc.settledStepIdx;

  // 2. Append new WAL steps (including a new ERROR_MESSAGE + PLANNER_RESPONSE)
  const db2 = new DatabaseSync(dbPath);
  const insStep2 = db2.prepare(
    'INSERT INTO steps (idx, step_type, status, metadata, step_payload) VALUES (?, ?, ?, ?, ?)'
  );
  const insGen2 = db2.prepare('INSERT INTO gen_metadata (idx, data) VALUES (?, ?)');
  insStep2.run(
    stepIdx,
    17,
    3,
    encodeStepMeta({ createdSec: ts, stepIndex: stepIdx, includeUsage: false }),
    encodeErrorStepPayload('stream idle timeout', 504)
  );
  stepIdx += 1;
  ts += 1;
  for (let k = 0; k < 5; k += 1) {
    insStep2.run(
      stepIdx,
      15,
      3,
      encodeStepMeta({
        createdSec: ts,
        finishedSec: ts + 5,
        stepIndex: stepIdx,
        modelEnumInt: 1535,
        inputTokens: 3500,
        cacheReadTokens: 80000,
        outputTokens: 600,
      }),
      null
    );
    insGen2.run(
      genIdx++,
      encodeGenMeta({
        stepIndices: [stepIdx],
        modelEnumInt: 1535,
        ttftSec: 1,
        maxContextTokens: 512000,
      })
    );
    stepIdx += 1;
    ts += 7;
  }
  db2.close();

  const afterGrowth = resolveCliLocalSessionMetrics({
    cliRoot,
    stdinData: { conversation_id: cid, agent_state: 'running' },
  });
  const ref2 = computeFullScanReference(dbPath, cid);
  assertMatchesReference(afterGrowth, ref2, 'after incremental WAL growth');
  assert.equal(afterGrowth.stepCount, ref1.stepCount + 5);

  const memo2 = JSON.parse(readFileSync(memoFile, 'utf8'));
  assert.ok(
    memo2.sessions[cid].acc.settledStepIdx > settledAfterPass1,
    `expected watermark to advance (${settledAfterPass1} -> ${memo2.sessions[cid].acc.settledStepIdx})`
  );

  // 3. Rewind / truncate past settledStepIdx -> watermark check invalidates stale accumulator cleanly
  const db3 = new DatabaseSync(dbPath);
  db3.prepare('DELETE FROM steps WHERE idx >= 10').run();
  db3.prepare('DELETE FROM gen_metadata WHERE idx >= 8').run();
  db3.close();

  const afterRewind = resolveCliLocalSessionMetrics({
    cliRoot,
    stdinData: { conversation_id: cid, agent_state: 'idle' },
  });
  const ref3 = computeFullScanReference(dbPath, cid);
  assertMatchesReference(afterRewind, ref3, 'after DB rewind/truncation');
  assert.ok(afterRewind.stepCount < ref2.stepCount);
});

test('CLI statusline cold-start budgeted backfill avoids timeouts, serves live tail immediately, and preserves multi-session LRU across tabs', (t) => {
  const tempRoot = mkdtempSync(join(tmpdir(), 'agy-sl-budget-'));
  const prevDataDir = process.env.USAGE_MONITOR_DATA_DIR;
  t.after(() => {
    if (prevDataDir === undefined) delete process.env.USAGE_MONITOR_DATA_DIR;
    else process.env.USAGE_MONITOR_DATA_DIR = prevDataDir;
    rmSync(tempRoot, { recursive: true, force: true });
  });

  const cliRoot = join(tempRoot, 'antigravity-cli');
  const convDir = join(cliRoot, 'conversations');
  const dataDir = join(tempRoot, 'data');
  mkdirSync(convDir, { recursive: true });
  mkdirSync(dataDir, { recursive: true });
  process.env.USAGE_MONITOR_DATA_DIR = dataDir;

  const cidBig = 'aaaaaaaa-1111-4222-8333-444444444444';
  const cidSmall = 'bbbbbbbb-1111-4222-8333-444444444444';
  const bigDbPath = join(convDir, `${cidBig}.db`);
  const smallDbPath = join(convDir, `${cidSmall}.db`);

  // Build > 400 gen_metadata rows so a timeBudgetMs=0 cold tick stops after chunk 1
  const bigDb = createConvDb(bigDbPath, cidBig);
  bigDb.exec('BEGIN');
  const insStep = bigDb.prepare(
    'INSERT INTO steps (idx, step_type, status, metadata, step_payload) VALUES (?, ?, ?, ?, ?)'
  );
  const insGen = bigDb.prepare('INSERT INTO gen_metadata (idx, data) VALUES (?, ?)');
  let ts = 1796100000;
  for (let i = 0; i < 460; i += 1) {
    insStep.run(
      i,
      15,
      3,
      encodeStepMeta({
        createdSec: ts,
        finishedSec: ts + 5,
        stepIndex: i,
        modelEnumInt: 1535,
        inputTokens: 1000,
        cacheReadTokens: 40000,
        outputTokens: 400,
      }),
      null
    );
    insGen.run(
      i,
      encodeGenMeta({
        stepIndices: [i],
        modelEnumInt: 1535,
        ttftSec: 1,
        maxContextTokens: 512000,
      })
    );
    ts += 6;
  }
  bigDb.exec('COMMIT');
  bigDb.close();

  const smallDb = createConvDb(smallDbPath, cidSmall);
  smallDb
    .prepare('INSERT INTO steps (idx, step_type, status, metadata, step_payload) VALUES (?, ?, ?, ?, ?)')
    .run(
      0,
      15,
      3,
      encodeStepMeta({
        createdSec: ts,
        finishedSec: ts + 6,
        stepIndex: 0,
        modelEnumInt: 1535,
        inputTokens: 1500,
        cacheReadTokens: 18500,
        outputTokens: 500,
      }),
      null
    );
  smallDb
    .prepare('INSERT INTO gen_metadata (idx, data) VALUES (?, ?)')
    .run(0, encodeGenMeta({ stepIndices: [0], modelEnumInt: 1535, ttftSec: 1, maxContextTokens: 512000 }));
  smallDb.close();

  // Tick 1 with zero budget: stops after 1 chunk, serves exact live tail metrics, keeps cumulative null (no partial totals)
  const tick1 = resolveCliLocalSessionMetrics({
    cliRoot,
    stdinData: { conversation_id: cidBig, agent_state: 'running' },
    timeBudgetMs: 0,
  });
  assert.equal(tick1.found, true);
  assert.equal(tick1.tps, 100);
  assert.equal(tick1.ttft, 1);
  assert.equal(tick1.cacheHitPct, 97.6);
  assert.equal(tick1.stepCount, null);
  assert.equal(tick1.sessionCost, null);
  assert.equal(tick1.sessionTokens, null);

  // Verify buildMergedCliCapsuleContext gracefully falls back to stdin/snapshot during backfill
  const mergedDuringBackfill = buildMergedCliCapsuleContext({
    stdinData: {
      conversation_id: cidBig,
      agent_state: 'running',
      cost: { total_usd: 12.34 },
      context_window: { total_input_tokens: 90000, total_output_tokens: 10000 },
    },
    localMetrics: tick1,
    snapshot: {
      updatedAtMs: Date.now(),
      activeConversation: { cascadeId: cidBig, stepCount: 460, avgTokPerSec: 99.5 },
    },
  });
  assert.equal(mergedDuringBackfill.tps, 100);
  assert.equal(mergedDuringBackfill.sessionCost, 12.34);
  assert.equal(mergedDuringBackfill.sessionTokens, 100000);
  assert.equal(mergedDuringBackfill.stepCount, 460);
  assert.equal(mergedDuringBackfill.avgTps, 99.5);

  // Interleave another CLI tab (cidSmall) — must NOT evict or corrupt cidBig's partial backfill checkpoint!
  const smallMetrics = resolveCliLocalSessionMetrics({
    cliRoot,
    stdinData: { conversation_id: cidSmall, agent_state: 'idle' },
  });
  assert.equal(smallMetrics.found, true);
  assert.equal(smallMetrics.stepCount, 1);

  const memoMid = JSON.parse(readFileSync(join(dataDir, 'cli-statusline-traj-memo.json'), 'utf8'));
  assert.equal(memoMid.sessions[cidBig].acc.complete, false);
  assert.ok(memoMid.sessions[cidBig].acc.settledGenIdx > 0);
  assert.equal(memoMid.sessions[cidSmall].acc.complete, true);

  // Tick 2 on cidBig: resumes from saved chunk checkpoint and finishes exact full metrics
  const tick2 = resolveCliLocalSessionMetrics({
    cliRoot,
    stdinData: { conversation_id: cidBig, agent_state: 'running' },
    timeBudgetMs: 5000,
  });
  const refBig = computeFullScanReference(bigDbPath, cidBig);
  assertMatchesReference(tick2, refBig, 'resumed backfill completion');
  assert.equal(tick2.stepCount, 460);

  const memoDone = JSON.parse(readFileSync(join(dataDir, 'cli-statusline-traj-memo.json'), 'utf8'));
  assert.equal(memoDone.sessions[cidBig].acc.complete, true);
  assert.equal(memoDone.sessions[cidSmall].acc.complete, true);
});

test('readLocalCliRunningSummaries matches readLocalSummaryIndex for active, stale, killed, and subagent rows without full-table raw_summary scan', (t) => {
  const tempRoot = mkdtempSync(join(tmpdir(), 'agy-sl-sum-'));
  t.after(() => {
    rmSync(tempRoot, { recursive: true, force: true });
  });

  const cliRoot = join(tempRoot, 'antigravity-cli');
  mkdirSync(cliRoot, { recursive: true });
  const sumDbPath = join(cliRoot, 'conversation_summaries.db');
  const db = new DatabaseSync(sumDbPath);
  db.exec(`
    CREATE TABLE conversation_summaries (
      conversation_id TEXT PRIMARY KEY,
      title TEXT,
      status TEXT,
      parent_conversation_id TEXT,
      agent_name TEXT,
      not_fully_idle INTEGER,
      killed INTEGER,
      step_count INTEGER,
      last_modified_time TEXT,
      app_data_dir TEXT
    );
  `);

  const nowIso = '2026-12-27T12:00:00Z';
  const freshIso = '2026-12-27T11:58:00Z';
  const staleIso = '2026-12-27T10:00:00Z';
  const ins = db.prepare(
    `INSERT INTO conversation_summaries
     (conversation_id, title, status, parent_conversation_id, agent_name, not_fully_idle, killed, step_count, last_modified_time, app_data_dir)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`
  );

  // 150 historical idle sessions
  for (let i = 0; i < 150; i += 1) {
    ins.run(
      `00000000-0000-4000-8000-${String(i).padStart(12, '0')}`,
      `Idle ${i}`,
      'CASCADE_RUN_STATUS_IDLE',
      '',
      '',
      0,
      0,
      10,
      staleIso,
      'antigravity-cli'
    );
  }
  // 1 fresh running root
  ins.run(
    'aaaaaaaa-0000-4000-8000-000000000001',
    'Active Root',
    'CASCADE_RUN_STATUS_RUNNING',
    '',
    '',
    1,
    0,
    5,
    freshIso,
    'antigravity-cli'
  );
  // 1 fresh running subagent
  ins.run(
    'aaaaaaaa-0000-4000-8000-000000000002',
    'Active Sub',
    'CASCADE_RUN_STATUS_RUNNING',
    'aaaaaaaa-0000-4000-8000-000000000001',
    'research',
    1,
    0,
    2,
    freshIso,
    'antigravity-cli'
  );
  // 1 stale running root (older than 10 min)
  ins.run(
    'aaaaaaaa-0000-4000-8000-000000000003',
    'Stale Root',
    'CASCADE_RUN_STATUS_RUNNING',
    '',
    '',
    1,
    0,
    5,
    staleIso,
    'antigravity-cli'
  );
  // 1 killed root with not_fully_idle=1 (must be excluded by !killed guard)
  ins.run(
    'aaaaaaaa-0000-4000-8000-000000000004',
    'Killed Root',
    '',
    '',
    '',
    1,
    1,
    5,
    freshIso,
    'antigravity-cli'
  );
  db.close();

  const nowMs = Date.parse(nowIso);
  const fast = readLocalCliRunningSummaries(cliRoot, { nowMs, staleWindowMs: 10 * 60 * 1000 });
  const fullMap = readLocalSummaryIndex([cliRoot]);

  let expectedRoots = 0;
  let expectedSubs = 0;
  const expectedIds = [];
  for (const [cidKey, summary] of fullMap.entries()) {
    const fresh =
      summary.status === 'CASCADE_RUN_STATUS_RUNNING' &&
      summary.lastModifiedMs > 0 &&
      nowMs - summary.lastModifiedMs <= 10 * 60 * 1000;
    if (!fresh) continue;
    if (summary.parentConversationId) expectedSubs += 1;
    else {
      expectedRoots += 1;
      expectedIds.push(cidKey);
    }
  }

  assert.equal(fast.available, true);
  assert.equal(fast.runningRootCount, expectedRoots);
  assert.equal(fast.runningSubCount, expectedSubs);
  assert.deepEqual(fast.freshRunningRootIds.sort(), expectedIds.sort());
  assert.equal(fast.runningRootCount, 1);
  assert.equal(fast.runningSubCount, 1);
});
