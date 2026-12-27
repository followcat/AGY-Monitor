/**
 * @fileoverview Antigravity CLI (`agy`) 轻量底部状态栏入口 (`cli-statusline.mjs`)。
 *
 * 由 `agy` TUI 在会话状态变更时通过 `statusLine` 配置拉起（300ms 节流，stdin 传入 `StatusLineData` JSON）：
 * 1. 秒级合并三路数据源：
 *    - `stdin` 实时状态（`agent_state`、`context_window.used_percentage`、`cost`、`subagents`、`cwd`）；
 *    - `~/.gemini/antigravity-cli/conversations/<cid>.db` 最新一步的纳秒级 `TPS` / `TTFT` / 缓存命中率；
 *    - `DATA_DIR/cli-status-snapshot.json` 中的跨端在线会话计数与性能快照；
 * 2. 联动用户偏好设置中的胶囊槽位顺序（`topbarCapsuleSlots`）与开关（`enableCliStatusLine`），
 *    向 `stdout` 输出单行 24-bit ANSI 状态胶囊。
 *
 * 同时支持直接在 `/statusline` 命令末尾传入定制参数，及手动管理命令：
 * - `--slots tps,ttft,cache_hit,session_cost,context`（支持预设名 `compact` / `balanced` / `full` / `auto`）
 * - `--preset compact|balanced|full`
 * - `--multi` / `--no-multi`（开关多会话计数指示）
 * - `--anomaly` / `--no-anomaly`（开关最近一步异常角标）
 * - `--lang zh-CN|en-US|auto`、`--no-color`
 * - `node sidecars/panel/cli-statusline.mjs --install [--preset full --no-multi ...]`
 * - `node sidecars/panel/cli-statusline.mjs --uninstall`
 */

import { existsSync, readdirSync, statSync } from 'node:fs';
import { homedir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  HELD_BURST_MIN_BASELINE_SAMPLES,
  HELD_BURST_PACE_MULTIPLIER,
  HELD_SHARE,
  MEASUREMENT_VERSION,
  extractLiveActivity,
  extractModelSteps,
  speedMetric,
  summarizeSpeed,
  summarizeTtft,
} from './trajectory-metrics.mjs';
import {
  readLocalCliRunningSummaries,
  readLocalSqliteLiveTail,
  readLocalSqliteParentLink,
  readLocalSqliteStatuslineSlice,
  readLocalSummaryIndex,
  readLocalSummaryParentId,
} from './backend/cli-sqlite-reader.mjs';
import { computeSqliteWalSig, withReadOnlySqliteDb } from './backend/sqlite-client.mjs';
import {
  buildTranscriptFallbackTrajectory,
  resolveTranscriptPathInLogsDir,
} from './backend/transcript-fallback.mjs';
import {
  buildCliJsonStatusOutput,
  ensureCliStatusLineConfigured,
  formatCliStatusLineCapsule,
  normalizeCliStatusLineGaugeStyle,
} from './backend/cli-statusline-config.mjs';
import {
  CLI_STATUS_SNAPSHOT_FILE,
  CLI_STATUSLINE_PRESETS,
  DATA_DIR,
  TOPBAR_SLOT_KEYS,
  loadJson,
  loadSettings,
  normalizeCliStatusLineSlots,
  resolveEffectiveCliStatusLineSlots,
  roundMetric,
} from './backend/config.mjs';
import { writeJsonAtomicSync } from './backend/fs-atomic.mjs';
import { computeStepCost, createStepModelResolver } from './backend/model-pricing.mjs';
import { findRecentStepTokPerSec, medianSpeed } from './shared/telemetry-display-rules.mjs';
import { normalizePathForWorkspaceMatch } from './shared/workspace-uri.mjs';

const CLI_RUNNING_STALE_MS = 10 * 60 * 1000;
const SNAPSHOT_LIVE_RUNNING_TTL_MS = 20 * 1000;
const TRAJ_MEMO_SCHEMA_VERSION = 3;
const MAX_MEMO_SESSIONS = 8;
const TAIL_KEEP_STEPS = 24;
const LIVE_UNSETTLED_GUARD_WINDOW = 64;
const COLD_BACKFILL_BUDGET_MS = 850;
const BACKFILL_GEN_CHUNK_SIZE = 400;
const BACKFILL_STEP_CHUNK_SIZE = 1000;
const SPEED_EXACT_LIMIT = 512;
const TPS_CARRY_WINDOW_MS = 120_000;
const NS_PER_SECOND = 1e9;

const TERMINAL_STEP_STATUSES = new Set([
  'CORTEX_STEP_STATUS_DONE',
  'CORTEX_STEP_STATUS_CLEARED',
  'CORTEX_STEP_STATUS_ERROR',
  'CORTEX_STEP_STATUS_CANCELED',
  'CORTEX_STEP_STATUS_CANCELLED',
  'CORTEX_STEP_STATUS_INTERRUPTED',
]);

function loadFreshestCliStatusSnapshot(geminiBase) {
  if (String(process.env.USAGE_MONITOR_DATA_DIR || '').trim()) {
    return loadJson(CLI_STATUS_SNAPSHOT_FILE, null);
  }
  const candidates = [
    CLI_STATUS_SNAPSHOT_FILE,
    join(geminiBase, 'antigravity', 'sidecar_data', 'agy-monitor', 'panel', 'data', 'cli-status-snapshot.json'),
    join(geminiBase, 'antigravity-cli', 'sidecar_data', 'agy-monitor', 'panel', 'data', 'cli-status-snapshot.json'),
  ];
  let best = null;
  let bestTs = -1;
  const seen = new Set();
  for (const file of candidates) {
    const key = process.platform === 'win32' ? file.toLowerCase() : file;
    if (seen.has(key)) continue;
    seen.add(key);
    const snap = loadJson(file, null);
    if (!snap || typeof snap !== 'object') continue;
    const ts = Number.isFinite(Number(snap.updatedAtMs)) ? Number(snap.updatedAtMs) : 0;
    if (!best || ts > bestTs) {
      best = snap;
      bestTs = ts;
    }
  }
  return best;
}

function readStdinJsonWithTimeout(timeoutMs = 220) {
  if (process.stdin.isTTY) {
    return Promise.resolve(null);
  }
  return new Promise((resolveDone) => {
    const chunks = [];
    let settled = false;
    const finish = () => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      try {
        process.stdin.pause();
      } catch {
        // 忽略关闭异常
      }
      const raw = Buffer.concat(chunks).toString('utf8').trim();
      if (!raw) {
        resolveDone(null);
        return;
      }
      try {
        const parsed = JSON.parse(raw);
        resolveDone(parsed && typeof parsed === 'object' ? parsed : null);
      } catch {
        resolveDone(null);
      }
    };
    const timer = setTimeout(finish, timeoutMs);
    timer.unref?.();
    process.stdin.on('data', (chunk) => {
      chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk), 'utf8'));
    });
    process.stdin.on('end', finish);
    process.stdin.on('error', finish);
    process.stdin.resume();
  });
}

function normalizePathForMatch(rawPath) {
  return normalizePathForWorkspaceMatch(rawPath);
}

function extractConversationIdFromStdin(stdinData) {
  if (!stdinData || typeof stdinData !== 'object') return '';
  const direct = String(
    stdinData.conversation_id ||
      stdinData.conversationId ||
      stdinData.session_id ||
      stdinData.sessionId ||
      process.env.ANTIGRAVITY_CONVERSATION_ID ||
      ''
  )
    .trim()
    .toLowerCase();
  if (/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/.test(direct)) {
    return direct;
  }
  const transcriptPath = String(stdinData.transcript_path || stdinData.transcriptPath || '');
  const m = transcriptPath.match(
    /[\\/]([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})[\\/]/i
  );
  return m ? m[1].toLowerCase() : '';
}

function findConversationIdByWorkspaceFts(cliRoot, cwd) {
  if (!cwd) return '';
  const summariesDbPath = join(cliRoot, 'conversation_summaries.db');
  if (!existsSync(summariesDbPath)) return '';

  const normCwd = normalizePathForMatch(cwd);
  if (!normCwd) return '';

  try {
    const matched = withReadOnlySqliteDb(summariesDbPath, (db) => {
      const rows = db
        .prepare(
          `SELECT conversation_id, workspace, last_modified_time
             FROM conversations_fts
            WHERE chunk_index = -1
            ORDER BY last_modified_time DESC
            LIMIT 40`
        )
        .all();
      for (const row of rows || []) {
        const ws = normalizePathForMatch(row?.workspace);
        const cid = String(row?.conversation_id || '').trim().toLowerCase();
        if (cid && ws && ws === normCwd) {
          return cid;
        }
      }
      return '';
    });
    return matched || '';
  } catch {
    // 忽略不存在 conversations_fts 表或读取失败
    return '';
  }
}

function resolveCliTranscriptPath(cliRoot, cid) {
  if (!cliRoot || !cid) return '';
  return resolveTranscriptPathInLogsDir(join(cliRoot, 'brain', cid, '.system_generated', 'logs'));
}

function createEmptySqliteAccumulator({ dbPath, bounds, genesisSig }) {
  return {
    version: TRAJ_MEMO_SCHEMA_VERSION,
    complete: false,
    dbPath,
    minStepIdx: Number(bounds?.minStepIdx ?? -1),
    minGenIdx: Number(bounds?.minGenIdx ?? -1),
    genesisSig: String(genesisSig || ''),
    settledStepIdx: -1,
    settledStepSig: '',
    settledGenIdx: -1,
    settledGenSig: '',
    stepCount: 0,
    totalInputTokens: 0,
    totalCacheReadTokens: 0,
    totalOutputTokens: 0,
    sessionCostUsd: 0,
    hasPricedStep: false,
    latestStepCostUsd: null,
    latestCacheHitPct: null,
    latestPromptTokens: null,
    latestContextTokens: 0,
    latestLimitTokens: 0,
    hasReportedLimit: false,
    latestTtft: null,
    sessionAnomalyCount: 0,
    latestAnomaly: null,
    latestModelHint: '',
    ttftSumSec: 0,
    ttftSampleCount: 0,
    speedByModel: {},
    heldBurstByModel: {},
    orchestratorExecModels: [],
    lastExplicitDonor: null,
    lastExplicitDonorByProvider: {},
    recentSpeedCarry: [],
    hasHumanUserTurn: false,
  };
}

function cloneSpeedByModel(speedByModel) {
  const out = {};
  for (const [k, b] of Object.entries(speedByModel || {})) {
    if (!b || typeof b !== 'object') continue;
    out[k] = {
      count: Number(b.count || 0),
      exact: Array.isArray(b.exact) ? b.exact.slice() : null,
      hist10: b.hist10 && typeof b.hist10 === 'object' ? { ...b.hist10 } : null,
    };
  }
  return out;
}

function cloneSqliteAccumulator(acc) {
  return {
    ...acc,
    latestAnomaly: acc.latestAnomaly ? { ...acc.latestAnomaly } : null,
    speedByModel: cloneSpeedByModel(acc.speedByModel),
    heldBurstByModel: cloneSpeedByModel(acc.heldBurstByModel),
    orchestratorExecModels: Array.isArray(acc.orchestratorExecModels)
      ? acc.orchestratorExecModels.slice()
      : [],
    lastExplicitDonor: acc.lastExplicitDonor ? { ...acc.lastExplicitDonor } : null,
    lastExplicitDonorByProvider: Object.fromEntries(
      Object.entries(acc.lastExplicitDonorByProvider || {}).map(([k, v]) => [k, { ...v }])
    ),
    recentSpeedCarry: Array.isArray(acc.recentSpeedCarry)
      ? acc.recentSpeedCarry.map((r) => ({ ...r }))
      : [],
  };
}

function addRateToBucket(speedByModel, modelKey, rate) {
  if (!(rate > 0) || !Number.isFinite(rate)) return;
  const key = modelKey || 'unknown';
  let bucket = speedByModel[key];
  if (!bucket) {
    bucket = { count: 0, exact: [], hist10: null };
    speedByModel[key] = bucket;
  }
  if (bucket.exact) {
    if (bucket.exact.length < SPEED_EXACT_LIMIT) {
      bucket.exact.push(rate);
      bucket.count += 1;
      return;
    }
    const hist10 = {};
    for (const r of bucket.exact) {
      const bin = String(Math.round(r * 10));
      hist10[bin] = (hist10[bin] || 0) + 1;
    }
    bucket.exact = null;
    bucket.hist10 = hist10;
  }
  if (!bucket.hist10) bucket.hist10 = {};
  const bin = String(Math.round(rate * 10));
  bucket.hist10[bin] = (bucket.hist10[bin] || 0) + 1;
  bucket.count += 1;
}

function removeRateFromBucket(speedByModel, modelKey, rate) {
  const bucket = speedByModel[modelKey || 'unknown'];
  if (!bucket || bucket.count <= 0) return;
  if (bucket.exact) {
    const idx = bucket.exact.findIndex((v) => Math.abs(v - rate) < 1e-9);
    if (idx >= 0) {
      bucket.exact.splice(idx, 1);
      bucket.count -= 1;
    }
    return;
  }
  if (bucket.hist10) {
    const bin = String(Math.round(rate * 10));
    const cur = Number(bucket.hist10[bin] || 0);
    if (cur > 0) {
      if (cur === 1) delete bucket.hist10[bin];
      else bucket.hist10[bin] = cur - 1;
      bucket.count -= 1;
    }
  }
}

function medianFromHist10(hist10, totalCount) {
  if (!(totalCount > 0) || !hist10) return null;
  const entries = Object.entries(hist10)
    .map(([k, v]) => [Number(k), Number(v)])
    .filter(([k, v]) => Number.isFinite(k) && v > 0)
    .sort((a, b) => a[0] - b[0]);
  if (entries.length === 0) return null;
  const lowerRank = Math.floor((totalCount - 1) / 2);
  const upperRank = Math.floor(totalCount / 2);
  let seen = 0;
  let lowerVal = null;
  for (const [bin, cnt] of entries) {
    seen += cnt;
    if (seen <= lowerRank) continue;
    const val = bin / 10;
    if (lowerVal === null) lowerVal = val;
    if (seen > upperRank) {
      return (lowerVal + val) / 2;
    }
  }
  return lowerVal;
}

function medianFromSpeedBucket(bucket) {
  if (!bucket || !(bucket.count > 0)) return null;
  if (bucket.exact) {
    return medianSpeed(bucket.exact);
  }
  return medianFromHist10(bucket.hist10, bucket.count);
}

function medianAcrossSpeedBuckets(speedByModel) {
  const buckets = Object.values(speedByModel || {}).filter((b) => b && b.count > 0);
  if (buckets.length === 0) return null;
  if (buckets.every((b) => Array.isArray(b.exact))) {
    const all = [];
    for (const b of buckets) {
      for (const r of b.exact) all.push(r);
    }
    return medianSpeed(all);
  }
  const merged = {};
  let total = 0;
  for (const b of buckets) {
    if (Array.isArray(b.exact)) {
      for (const r of b.exact) {
        const bin = String(Math.round(r * 10));
        merged[bin] = (merged[bin] || 0) + 1;
        total += 1;
      }
    } else if (b.hist10) {
      for (const [bin, cnt] of Object.entries(b.hist10)) {
        const n = Number(cnt || 0);
        if (n > 0) {
          merged[bin] = (merged[bin] || 0) + n;
          total += n;
        }
      }
    }
  }
  return medianFromHist10(merged, total);
}

function isRelativeHeldBurstCandidate(step) {
  if (
    !step ||
    step.isImageGenStep ||
    !(step.totalTokPerSec > 0) ||
    !(step.decodeDurationSec > 0) ||
    !(step.nativeTtftSec > 0)
  ) {
    return false;
  }
  const decodeNs = Math.round(step.decodeDurationSec * NS_PER_SECOND);
  const ttftNs = Math.round(step.nativeTtftSec * NS_PER_SECOND);
  return ttftNs > HELD_SHARE * decodeNs;
}

function isExplicitCompactionDonor(step) {
  return Boolean(
    step &&
      !step.isImageGenStep &&
      step.modelKey &&
      step.modelKey !== 'unknown' &&
      step.modelSource !== 'inferred_compaction' &&
      step.modelSource !== 'legacy_unverified'
  );
}

function makeDonorSnapshot(step) {
  return {
    modelKey: String(step.modelKey || ''),
    responseModel: String(step.responseModel || ''),
    modelDisplayName: String(step.modelDisplayName || ''),
    apiProvider: String(step.apiProvider || ''),
    maxContextBudgetTokens: Number(step.maxContextBudgetTokens || 0),
  };
}

function applyPriorCompactionDonors(modelSteps, acc) {
  if (!Array.isArray(modelSteps) || modelSteps.length === 0) return modelSteps;
  let lastDonor = acc.lastExplicitDonor;
  const donorByProv = acc.lastExplicitDonorByProvider || {};
  return modelSteps.map((step) => {
    if (!step?.isCompactionStep) return step;
    const needsModel = !step.modelKey || step.modelKey === 'unknown';
    const needsUpstream = step.modelSource === 'inferred_compaction' && !step.responseModel;
    if (!needsModel && !needsUpstream) return step;
    const prov = String(step.apiProvider || '');
    const candidates = [
      ...(prov && donorByProv[prov] ? [donorByProv[prov]] : []),
      ...(lastDonor ? [lastDonor] : []),
    ];
    const donor = candidates.find((cand) => {
      if (!cand?.modelKey || cand.modelKey === 'unknown') return false;
      if (!needsModel) return cand.modelKey === step.modelKey && Boolean(cand.responseModel);
      return true;
    });
    if (!donor) return step;
    const nextModelKey = needsModel ? donor.modelKey : step.modelKey;
    const nextModelSource = needsModel ? 'inferred_compaction' : step.modelSource;
    const sameModel = donor.modelKey === nextModelKey;
    const nextResponseModel = step.responseModel || (sameModel ? donor.responseModel || '' : '');
    const nextDisplayName = step.modelDisplayName || (sameModel ? donor.modelDisplayName || '' : '');
    const nextMaxBudget =
      !step.reportedContextLimitTokens && donor.maxContextBudgetTokens > 0
        ? donor.maxContextBudgetTokens
        : step.maxContextBudgetTokens;
    return {
      ...step,
      modelKey: nextModelKey,
      modelSource: nextModelSource,
      responseModel: nextResponseModel,
      modelDisplayName: nextDisplayName,
      maxContextBudgetTokens: nextMaxBudget,
    };
  });
}

function collectOrchestratorModelsFromGenRecords(acc, genRecords) {
  const existing = new Set(acc.orchestratorExecModels || []);
  for (const rec of genRecords || []) {
    const pc = rec?.gm?.plannerConfig;
    const execModel = pc?.planExecuteConfig?.executionModel;
    if (typeof execModel !== 'string' || !execModel.trim()) continue;
    const cleanExec = execModel.trim();
    const cleanPlan = String(pc?.planModel || '').trim();
    if (
      /orchestrator|MODEL_PLACEHOLDER_M(?:667|681|537)\b/i.test(
        `${pc?.modelName || ''} ${cleanPlan}`
      ) ||
      (cleanPlan && cleanExec !== cleanPlan)
    ) {
      existing.add(cleanExec);
    }
  }
  acc.orchestratorExecModels = Array.from(existing);
}

function foldModelStepsIntoAcc(acc, modelSteps, resolveStepModel) {
  for (const step of modelSteps) {
    acc.stepCount += 1;
    const inTok = Math.max(0, Number(step.inputTokens || 0));
    const cacheTok = Math.max(0, Number(step.cacheReadTokens || 0));
    const outTok = Math.max(0, Number(step.outputTokens || 0));
    const promptTok = inTok + cacheTok;

    acc.totalInputTokens += inTok;
    acc.totalCacheReadTokens += cacheTok;
    acc.totalOutputTokens += outTok;

    if (step.anomaly && Number(step.anomaly.count) > 0) {
      acc.sessionAnomalyCount += Number(step.anomaly.count);
    }

    const modelInfo = resolveStepModel(step);
    if (modelInfo?.label || step.modelDisplayName || step.responseModel) {
      acc.latestModelHint = String(
        modelInfo?.label || step.modelDisplayName || step.responseModel || ''
      ).trim();
    }
    const stepUsd = computeStepCost(step, modelInfo?.pricing || null);
    if (stepUsd !== null && Number.isFinite(stepUsd)) {
      acc.sessionCostUsd += stepUsd;
      acc.latestStepCostUsd = stepUsd;
      acc.hasPricedStep = true;
    } else {
      acc.latestStepCostUsd = null;
    }

    if (promptTok > 0) {
      acc.latestCacheHitPct = +((cacheTok / promptTok) * 100).toFixed(1);
    }
    acc.latestPromptTokens = promptTok;
    if (step.isCompactionStep) {
      if (Number(step.estimatedContextTokens || 0) > 0) {
        acc.latestContextTokens = Number(step.estimatedContextTokens);
      }
    } else if (promptTok > 0) {
      acc.latestContextTokens = promptTok + outTok;
    } else if (Number(step.estimatedContextTokens || 0) > 0) {
      acc.latestContextTokens = Number(step.estimatedContextTokens);
    }
    if (Number(step.reportedContextLimitTokens || 0) > 0) {
      acc.latestLimitTokens = Number(step.reportedContextLimitTokens);
      acc.hasReportedLimit = true;
    } else if (
      !step.isCompactionStep &&
      !acc.hasReportedLimit &&
      Number(step.maxContextBudgetTokens || 0) > 0
    ) {
      acc.latestLimitTokens = Number(step.maxContextBudgetTokens);
    }

    if (!step.isCompactionStep && Number.isFinite(step.ttftSec) && step.ttftSec >= 0) {
      acc.latestTtft = step.ttftSec;
    }
    if (
      !step.isCompactionStep &&
      !step.isImageGenStep &&
      step.measurementVersion === MEASUREMENT_VERSION &&
      step.isComplete &&
      Number.isFinite(step.totalDurationSec) &&
      Number.isFinite(step.nativeTtftSec) &&
      step.nativeTtftSec >= 0 &&
      step.nativeTtftSec <= step.totalDurationSec + 0.01
    ) {
      acc.ttftSumSec += step.nativeTtftSec;
      acc.ttftSampleCount += 1;
    }

    const metric = speedMetric(step);
    const heldCand = isRelativeHeldBurstCandidate(step);
    if (!step.isCompactionStep && !step.isImageGenStep && metric.eligible && metric.value > 0) {
      addRateToBucket(acc.speedByModel, step.modelKey || 'unknown', metric.value);
      if (heldCand) {
        addRateToBucket(acc.heldBurstByModel, step.modelKey || 'unknown', metric.value);
      }
    }

    if (isExplicitCompactionDonor(step)) {
      const snap = makeDonorSnapshot(step);
      acc.lastExplicitDonor = snap;
      if (snap.apiProvider) {
        acc.lastExplicitDonorByProvider[snap.apiProvider] = snap;
      }
    }

    if (!step.isCompactionStep) {
      const createdAtMs = Number(step.createdAtMs || 0);
      acc.recentSpeedCarry.push({
        createdAtMs,
        modelKey: String(step.modelKey || ''),
        responseModel: String(step.responseModel || ''),
        modelDisplayName: String(step.modelDisplayName || ''),
        speedValue: metric.value,
        isCompactionStep: false,
        isImageGenStep: Boolean(step.isImageGenStep),
        isHeldBurstCandidate: heldCand,
      });
      if (acc.recentSpeedCarry.length > 24) {
        const cutoffMs = createdAtMs > 0 ? createdAtMs - TPS_CARRY_WINDOW_MS : 0;
        const trimmed =
          cutoffMs > 0
            ? acc.recentSpeedCarry.filter((item) => item.createdAtMs >= cutoffMs)
            : acc.recentSpeedCarry;
        acc.recentSpeedCarry = (trimmed.length > 0 ? trimmed : acc.recentSpeedCarry).slice(-24);
      }
    }

    if (step.anomaly && Number(step.anomaly.count) > 0) {
      acc.latestAnomaly = {
        primaryKind: String(step.anomaly.primaryKind || 'error'),
        count: Number(step.anomaly.count),
        severity: step.anomaly.severity === 'danger' ? 'danger' : 'warn',
        totalDelaySec: Number(step.anomaly.totalDelaySec || 0),
      };
    } else {
      acc.latestAnomaly = null;
    }
  }
}

function finalizeMetricsFromAccumulator(acc, { targetIsWaiting, waitingApproval }) {
  if (!(acc.stepCount > 0)) {
    return {
      found: false,
      targetIsWaiting: Boolean(targetIsWaiting),
      waitingApproval: Boolean(waitingApproval),
    };
  }

  // Replicate filterRelativeHeldBursts baselines across the full accumulated session
  const baselineByModel = new Map();
  for (const [mKey, bucket] of Object.entries(acc.speedByModel || {})) {
    if (bucket && bucket.count >= HELD_BURST_MIN_BASELINE_SAMPLES) {
      const med = medianFromSpeedBucket(bucket);
      if (med > 0) baselineByModel.set(mKey, med);
    }
  }

  const heldBurstByModel = acc.heldBurstByModel || {};
  const hasHeldCandidates = Object.values(heldBurstByModel).some((b) => b && b.count > 0);
  const filteredSpeedByModel =
    baselineByModel.size > 0 && hasHeldCandidates
      ? cloneSpeedByModel(acc.speedByModel)
      : acc.speedByModel;

  if (baselineByModel.size > 0 && hasHeldCandidates) {
    for (const [mKey, candBucket] of Object.entries(heldBurstByModel)) {
      if (!candBucket || !(candBucket.count > 0)) continue;
      const baseline = baselineByModel.get(mKey);
      if (!(baseline > 0)) continue;
      const threshold = HELD_BURST_PACE_MULTIPLIER * baseline;
      if (Array.isArray(candBucket.exact)) {
        for (const rate of candBucket.exact) {
          if (rate > threshold) {
            removeRateFromBucket(filteredSpeedByModel, mKey, rate);
          }
        }
      } else if (candBucket.hist10) {
        for (const [bin, cnt] of Object.entries(candBucket.hist10)) {
          const rate = Number(bin) / 10;
          const n = Number(cnt || 0);
          if (n > 0 && rate > threshold) {
            for (let i = 0; i < n; i += 1) {
              removeRateFromBucket(filteredSpeedByModel, mKey, rate);
            }
          }
        }
      }
    }
  }

  const carryList = (acc.recentSpeedCarry || []).map((item) => {
    if (!item.isHeldBurstCandidate || !(item.speedValue > 0)) return item;
    const baseline = baselineByModel.get(item.modelKey || 'unknown');
    if (baseline > 0 && item.speedValue > HELD_BURST_PACE_MULTIPLIER * baseline) {
      return { ...item, speedValue: null };
    }
    return item;
  });
  const latestTps =
    carryList.length > 0
      ? roundMetric(
          findRecentStepTokPerSec(carryList, (item) => item.speedValue, carryList.length - 1)
        )
      : null;
  const avgSpeedRaw = medianAcrossSpeedBuckets(filteredSpeedByModel);
  const avgTps = avgSpeedRaw != null ? +avgSpeedRaw.toFixed(1) : null;
  const avgTtft = acc.ttftSampleCount > 0 ? acc.ttftSumSec / acc.ttftSampleCount : null;
  const totalPromptAll = acc.totalInputTokens + acc.totalCacheReadTokens;
  const sessionCacheHitPct =
    totalPromptAll > 0 ? +((acc.totalCacheReadTokens / totalPromptAll) * 100).toFixed(1) : null;
  const resolvedUsedPct =
    acc.latestLimitTokens > 0 && acc.latestContextTokens > 0
      ? Math.min(100, +((acc.latestContextTokens / acc.latestLimitTokens) * 100).toFixed(1))
      : null;

  return {
    found: true,
    stepCount: acc.stepCount,
    targetIsWaiting: Boolean(targetIsWaiting),
    waitingApproval: Boolean(waitingApproval),
    tps: latestTps,
    avgTps,
    ttft: acc.latestTtft ?? avgTtft ?? null,
    stepCost: acc.latestStepCostUsd,
    sessionCost: acc.hasPricedStep ? acc.sessionCostUsd : null,
    cacheHitPct: acc.latestCacheHitPct ?? sessionCacheHitPct,
    latestPromptTokens: acc.latestPromptTokens,
    sessionTokens: acc.totalInputTokens + acc.totalCacheReadTokens + acc.totalOutputTokens,
    latestAnomaly: acc.latestAnomaly,
    sessionAnomalyCount: acc.sessionAnomalyCount,
    latestModelHint: acc.latestModelHint,
    hasReportedLimit: acc.hasReportedLimit,
    usedPct: resolvedUsedPct,
  };
}

function chooseSettledPrefix(slice, acc) {
  const steps = Array.isArray(slice?.steps) ? slice.steps : [];
  const genRecords = Array.isArray(slice?.genRecords) ? slice.genRecords : [];
  const bounds = slice?.bounds || { maxStepIdx: -1, maxGenIdx: -1 };

  if (steps.length === 0) {
    let nextStepIdx = acc.settledStepIdx;
    let nextStepSig = acc.settledStepSig;
    let nextGenIdx = acc.settledGenIdx;
    let nextGenSig = acc.settledGenSig;
    if (!slice?.reachedEnd) {
      if (slice.fetchedMaxStepIdx > acc.settledStepIdx && slice.rawLastStepSig) {
        nextStepIdx = slice.fetchedMaxStepIdx;
        nextStepSig = slice.rawLastStepSig;
      }
      if (slice.fetchedMaxGenIdx > acc.settledGenIdx && slice.rawLastGenSig) {
        nextGenIdx = slice.fetchedMaxGenIdx;
        nextGenSig = slice.rawLastGenSig;
      }
    }
    return {
      commitSteps: [],
      commitGenRecords: [],
      tailSteps: [],
      tailGenRecords: genRecords,
      newSettledStepIdx: nextStepIdx,
      newSettledStepSig: nextStepSig,
      newSettledGenIdx: nextGenIdx,
      newSettledGenSig: nextGenSig,
    };
  }

  let maxAllowedStepIdx = -1;
  if (slice.reachedEnd) {
    if (steps.length <= TAIL_KEEP_STEPS) {
      return {
        commitSteps: [],
        commitGenRecords: [],
        tailSteps: steps,
        tailGenRecords: genRecords,
        newSettledStepIdx: acc.settledStepIdx,
        newSettledStepSig: acc.settledStepSig,
        newSettledGenIdx: acc.settledGenIdx,
        newSettledGenSig: acc.settledGenSig,
      };
    }
    maxAllowedStepIdx = steps[steps.length - TAIL_KEEP_STEPS - 1].idx;
  } else {
    maxAllowedStepIdx = Math.min(
      Number(slice.fetchedMaxStepIdx),
      Number(bounds.maxStepIdx) - TAIL_KEEP_STEPS
    );
  }

  const liveGuardFloor = Number(bounds.maxStepIdx) - LIVE_UNSETTLED_GUARD_WINDOW;
  for (const st of steps) {
    const isModelOrGenStep =
      st.stepTypeNum === 15 ||
      st.stepTypeNum === 23 ||
      st.stepTypeNum === 91 ||
      st.type === 'CORTEX_STEP_TYPE_GENERATE_IMAGE';
    if (
      isModelOrGenStep &&
      st.idx > liveGuardFloor &&
      st.status &&
      !TERMINAL_STEP_STATUSES.has(st.status)
    ) {
      maxAllowedStepIdx = Math.min(maxAllowedStepIdx, st.idx - 1);
      break;
    }
  }

  let commitEndPos = -1;
  for (let i = steps.length - 1; i >= 0; i -= 1) {
    if (steps[i].idx <= maxAllowedStepIdx) {
      commitEndPos = i;
      break;
    }
  }

  // Never split a gen_metadata record across the commit boundary, and never end on a pending error/unresolved checkpoint
  let hasDonorSoFar = Boolean(acc.lastExplicitDonor);
  if (!hasDonorSoFar && commitEndPos >= 0) {
    for (let i = 0; i <= commitEndPos; i += 1) {
      const m = steps[i]?.metadata;
      const u = m?.modelUsage || m?.retryInfos?.[0]?.usage;
      if (steps[i].stepTypeNum !== 23 && (u?.model || m?.generatorModel)) {
        hasDonorSoFar = true;
        break;
      }
    }
  }

  let changed = true;
  while (changed && commitEndPos >= 0) {
    changed = false;
    while (
      commitEndPos >= 0 &&
      (steps[commitEndPos].stepTypeNum === 17 ||
        (steps[commitEndPos].stepTypeNum === 23 && !hasDonorSoFar))
    ) {
      commitEndPos -= 1;
      changed = true;
    }
    if (commitEndPos < 0) break;
    const candidateStepIdx = steps[commitEndPos].idx;
    for (const g of genRecords) {
      const sArr = g?.gm?.stepIndices;
      if (!Array.isArray(sArr) || sArr.length === 0) continue;
      let minS = Infinity;
      let maxS = -Infinity;
      for (const sIdx of sArr) {
        const n = Number(sIdx);
        if (n < minS) minS = n;
        if (n > maxS) maxS = n;
      }
      if (minS <= candidateStepIdx && maxS > candidateStepIdx) {
        while (commitEndPos >= 0 && steps[commitEndPos].idx >= minS) {
          commitEndPos -= 1;
        }
        changed = true;
        break;
      }
    }
  }

  if (commitEndPos < 0) {
    return {
      commitSteps: [],
      commitGenRecords: [],
      tailSteps: steps,
      tailGenRecords: genRecords,
      newSettledStepIdx: acc.settledStepIdx,
      newSettledStepSig: acc.settledStepSig,
      newSettledGenIdx: acc.settledGenIdx,
      newSettledGenSig: acc.settledGenSig,
    };
  }

  const commitSteps = steps.slice(0, commitEndPos + 1);
  const tailSteps = steps.slice(commitEndPos + 1);
  const newSettledStepIdx = commitSteps[commitSteps.length - 1].idx;
  const newSettledStepSig = commitSteps[commitSteps.length - 1].watermarkSig;

  let commitGenEnd = -1;
  for (let i = 0; i < genRecords.length; i += 1) {
    const sArr = genRecords[i]?.gm?.stepIndices || [];
    const crossesBoundary = sArr.some((sIdx) => Number(sIdx) > newSettledStepIdx);
    if (crossesBoundary) break;
    commitGenEnd = i;
  }
  const commitGenRecords = commitGenEnd >= 0 ? genRecords.slice(0, commitGenEnd + 1) : [];
  const tailGenRecords = commitGenEnd >= 0 ? genRecords.slice(commitGenEnd + 1) : genRecords;

  let newSettledGenIdx = acc.settledGenIdx;
  let newSettledGenSig = acc.settledGenSig;
  if (commitGenRecords.length > 0) {
    const lastG = commitGenRecords[commitGenRecords.length - 1];
    newSettledGenIdx = lastG.idx;
    newSettledGenSig = lastG.sig;
  } else if (tailGenRecords.length === 0 && !slice.reachedEnd && slice.fetchedMaxGenIdx > acc.settledGenIdx && slice.rawLastGenSig) {
    newSettledGenIdx = slice.fetchedMaxGenIdx;
    newSettledGenSig = slice.rawLastGenSig;
  }

  return {
    commitSteps,
    commitGenRecords,
    tailSteps,
    tailGenRecords,
    newSettledStepIdx,
    newSettledStepSig,
    newSettledGenIdx,
    newSettledGenSig,
  };
}

function loadMemoStore(cliTrajMemoFile) {
  const raw = loadJson(cliTrajMemoFile, null);
  if (!raw || typeof raw !== 'object') {
    return { version: TRAJ_MEMO_SCHEMA_VERSION, sessions: {}, otherWaiting: {} };
  }
  if (raw.version === TRAJ_MEMO_SCHEMA_VERSION && raw.sessions && typeof raw.sessions === 'object') {
    return {
      version: TRAJ_MEMO_SCHEMA_VERSION,
      sessions: raw.sessions,
      otherWaiting:
        raw.otherWaiting && typeof raw.otherWaiting === 'object' ? raw.otherWaiting : {},
    };
  }
  return {
    version: TRAJ_MEMO_SCHEMA_VERSION,
    sessions: {},
    otherWaiting:
      raw.otherWaiting && typeof raw.otherWaiting === 'object' ? raw.otherWaiting : {},
  };
}

function saveMemoStoreSession(cliTrajMemoFile, cidKey, sessionEntry, otherWaitingPatch) {
  const latest = loadMemoStore(cliTrajMemoFile);
  const nextSessions = { ...latest.sessions };
  if (cidKey && sessionEntry) {
    nextSessions[cidKey] = {
      ...sessionEntry,
      updatedAtMs: Date.now(),
    };
  }
  const keys = Object.keys(nextSessions);
  if (keys.length > MAX_MEMO_SESSIONS) {
    keys
      .sort((a, b) => Number(nextSessions[b]?.updatedAtMs || 0) - Number(nextSessions[a]?.updatedAtMs || 0))
      .slice(MAX_MEMO_SESSIONS)
      .forEach((staleKey) => {
        delete nextSessions[staleKey];
      });
  }
  try {
    writeJsonAtomicSync(
      cliTrajMemoFile,
      {
        version: TRAJ_MEMO_SCHEMA_VERSION,
        sessions: nextSessions,
        otherWaiting: {
          ...latest.otherWaiting,
          ...(otherWaitingPatch || {}),
        },
      },
      { indent: 0 }
    );
  } catch {
    // 忽略状态栏缓存写入异常，确保永不阻断输出
  }
}

function computeSqliteMetricsIncrementally({
  dbPath,
  targetCid,
  prevSessionMemo,
  timeBudgetMs = COLD_BACKFILL_BUDGET_MS,
}) {
  const resolveStepModel = createStepModelResolver(new Map());
  const startMs = Date.now();

  let acc =
    prevSessionMemo?.acc &&
    prevSessionMemo.acc.version === TRAJ_MEMO_SCHEMA_VERSION &&
    prevSessionMemo.acc.dbPath === dbPath
      ? cloneSqliteAccumulator(prevSessionMemo.acc)
      : null;

  let parentConversationId = '';
  let rootConversationId = '';

  const buildVerifyWatermark = (curAcc) =>
    curAcc
      ? {
          minStepIdx: curAcc.minStepIdx,
          settledStepIdx: curAcc.settledStepIdx,
          settledStepSig: curAcc.settledStepSig,
          minGenIdx: curAcc.minGenIdx,
          settledGenIdx: curAcc.settledGenIdx,
          settledGenSig: curAcc.settledGenSig,
          genesisSig: curAcc.genesisSig,
        }
      : null;

  const isColdOrBackfilling = !acc || !acc.complete;
  const maxChunks = isColdOrBackfilling ? 64 : 8;

  for (let chunk = 0; chunk < maxChunks; chunk += 1) {
    const useChunkLimits = !acc || !acc.complete;
    const slice = readLocalSqliteStatuslineSlice(dbPath, {
      cascadeId: targetCid,
      afterStepIdx: acc ? acc.settledStepIdx : -1,
      afterGenIdx: acc ? acc.settledGenIdx : -1,
      genLimit: useChunkLimits ? BACKFILL_GEN_CHUNK_SIZE : 0,
      stepLimit: useChunkLimits ? BACKFILL_STEP_CHUNK_SIZE : 0,
      payloadTailCount: 16,
      includeLastBreakdown: true,
      verifyWatermark: buildVerifyWatermark(acc),
    });
    if (!slice) return null;
    if (!parentConversationId && slice.parentConversationId) {
      parentConversationId = slice.parentConversationId;
    }
    if (!rootConversationId && slice.rootConversationId) {
      rootConversationId = slice.rootConversationId;
    }

    if (slice.validWatermark === false) {
      // DB was truncated, rewound, or replaced: discard stale accumulator and restart cleanly
      acc = null;
      continue;
    }
    if (slice.empty) {
      return {
        empty: true,
        parentConversationId,
        rootConversationId,
        acc: null,
        metrics: null,
      };
    }

    if (!acc) {
      acc = createEmptySqliteAccumulator({
        dbPath,
        bounds: slice.bounds,
        genesisSig: slice.genesisSig,
      });
    } else if (acc.minGenIdx < 0 && slice.bounds.minGenIdx >= 0) {
      acc.minGenIdx = slice.bounds.minGenIdx;
    }

    // Guard against out-of-order late gen_metadata referencing an already-settled step
    const hasOutOfOrderGen =
      acc.settledStepIdx >= 0 &&
      slice.genRecords.some((g) =>
        (g?.gm?.stepIndices || []).some((sIdx) => Number(sIdx) <= acc.settledStepIdx)
      );
    if (hasOutOfOrderGen) {
      acc = null;
      continue;
    }

    if (!acc.hasHumanUserTurn) {
      for (const st of slice.steps) {
        if (st.stepTypeNum === 14 || st.type === 'CORTEX_STEP_TYPE_USER_INPUT') {
          acc.hasHumanUserTurn = true;
          break;
        }
      }
    }

    const split = chooseSettledPrefix(slice, acc);
    if (split.commitSteps.length > 0 || split.commitGenRecords.length > 0) {
      collectOrchestratorModelsFromGenRecords(acc, split.commitGenRecords);
      const commitModelSteps = applyPriorCompactionDonors(
        extractModelSteps(
          split.commitSteps,
          split.commitGenRecords.map((g) => g.gm),
          {
            skipHeldBurstFilter: true,
            initialOrchestratorExecModels: acc.orchestratorExecModels,
            hasHumanUserTurnHint: acc.hasHumanUserTurn,
          }
        ),
        acc
      );
      foldModelStepsIntoAcc(acc, commitModelSteps, resolveStepModel);
    }

    const prevStepIdx = acc.settledStepIdx;
    const prevGenIdx = acc.settledGenIdx;
    acc.settledStepIdx = split.newSettledStepIdx;
    acc.settledStepSig = split.newSettledStepSig;
    acc.settledGenIdx = split.newSettledGenIdx;
    acc.settledGenSig = split.newSettledGenSig;

    if (slice.reachedEnd) {
      acc.complete = true;
      const tailRawSteps = split.tailSteps;
      const liveSourceSteps =
        tailRawSteps.length > 0 ? tailRawSteps : split.commitSteps.slice(-16);
      const targetLiveAct = extractLiveActivity(liveSourceSteps, true);
      const targetIsWaiting = Boolean(
        targetLiveAct?.phase === 'waiting' || targetLiveAct?.waitingApproval
      );
      const waitingApproval = Boolean(targetLiveAct?.waitingApproval);

      const overlayAcc = cloneSqliteAccumulator(acc);
      collectOrchestratorModelsFromGenRecords(overlayAcc, split.tailGenRecords);
      const tailModelSteps = applyPriorCompactionDonors(
        extractModelSteps(
          tailRawSteps,
          split.tailGenRecords.map((g) => g.gm),
          {
            skipHeldBurstFilter: true,
            initialOrchestratorExecModels: overlayAcc.orchestratorExecModels,
            hasHumanUserTurnHint: overlayAcc.hasHumanUserTurn,
          }
        ),
        overlayAcc
      );
      foldModelStepsIntoAcc(overlayAcc, tailModelSteps, resolveStepModel);
      const metrics = finalizeMetricsFromAccumulator(overlayAcc, {
        targetIsWaiting,
        waitingApproval,
      });
      return {
        empty: false,
        complete: true,
        parentConversationId,
        rootConversationId,
        acc,
        metrics,
      };
    }

    const madeProgress =
      acc.settledStepIdx > prevStepIdx || acc.settledGenIdx > prevGenIdx;
    if (!madeProgress || Date.now() - startMs >= timeBudgetMs) {
      break;
    }
  }

  // Time budget reached while cold-backfilling a very large DB:
  // serve exact live-tail metrics immediately and continue backfilling on subsequent ticks.
  const tailSlice = readLocalSqliteStatuslineSlice(dbPath, {
    cascadeId: targetCid,
    tailOnly: true,
    tailStepLimit: 64,
    tailGenLimit: 48,
    payloadTailCount: 16,
    includeLastBreakdown: true,
  });
  if (!tailSlice || tailSlice.empty) {
    return {
      empty: true,
      complete: false,
      parentConversationId,
      rootConversationId,
      acc,
      metrics: null,
    };
  }
  const targetLiveAct = extractLiveActivity(tailSlice.steps, true);
  const targetIsWaiting = Boolean(
    targetLiveAct?.phase === 'waiting' || targetLiveAct?.waitingApproval
  );
  const waitingApproval = Boolean(targetLiveAct?.waitingApproval);
  const tailAcc = createEmptySqliteAccumulator({
    dbPath,
    bounds: tailSlice.bounds,
    genesisSig: tailSlice.genesisSig,
  });
  collectOrchestratorModelsFromGenRecords(tailAcc, tailSlice.genRecords);
  const tailModelSteps = extractModelSteps(
    tailSlice.steps,
    tailSlice.genRecords.map((g) => g.gm),
    {
      skipHeldBurstFilter: true,
      initialOrchestratorExecModels: tailAcc.orchestratorExecModels,
      hasHumanUserTurnHint: Boolean(acc?.hasHumanUserTurn),
    }
  );
  foldModelStepsIntoAcc(tailAcc, tailModelSteps, resolveStepModel);
  const tailMetrics = finalizeMetricsFromAccumulator(tailAcc, {
    targetIsWaiting,
    waitingApproval,
  });
  return {
    empty: false,
    complete: false,
    parentConversationId: parentConversationId || tailSlice.parentConversationId || '',
    rootConversationId: rootConversationId || tailSlice.rootConversationId || '',
    acc,
    metrics: tailMetrics.found
      ? {
          ...tailMetrics,
          // Avoid reporting partial cumulative session totals while historical backfill is still running
          stepCount: null,
          avgTps: null,
          sessionCost: null,
          sessionTokens: null,
          sessionAnomalyCount: null,
        }
      : tailMetrics,
  };
}

/**
 * 解析当前 CLI 窗口对应的本地 `.db`（或降级 `.pb` + `transcript.jsonl`）会话轨迹并计算最新测速、延迟、缓存与成本指标。
 *
 * @param {{ cliRoot: string, stdinData?: object|null, nowMs?: number }} params
 */
export function resolveCliLocalSessionMetrics({
  cliRoot,
  stdinData = null,
  nowMs = Date.now(),
  timeBudgetMs = COLD_BACKFILL_BUDGET_MS,
}) {
  const convDir = join(cliRoot, 'conversations');
  const runningSummary = existsSync(cliRoot)
    ? readLocalCliRunningSummaries(cliRoot, { nowMs, staleWindowMs: CLI_RUNNING_STALE_MS })
    : { available: false, runningRootCount: 0, runningSubCount: 0, freshRunningRootIds: [] };

  const runningRootCount = runningSummary.runningRootCount;
  const runningSubCount = runningSummary.runningSubCount;
  const freshRunningRootIds = runningSummary.freshRunningRootIds;
  let lazySummariesMap = null;
  const getLazySummariesMap = () => {
    if (!lazySummariesMap) {
      lazySummariesMap = existsSync(cliRoot) ? readLocalSummaryIndex([cliRoot]) : new Map();
    }
    return lazySummariesMap;
  };

  if (!existsSync(convDir)) {
    return {
      found: false,
      runningRootCount,
      runningSubCount,
    };
  }

  let targetCid = extractConversationIdFromStdin(stdinData);
  const effectiveCwd =
    stdinData?.cwd ||
    stdinData?.workspace?.current_dir ||
    stdinData?.workspace?.project_dir ||
    '';
  if (!targetCid && effectiveCwd) {
    const ftsCid = findConversationIdByWorkspaceFts(cliRoot, effectiveCwd);
    if (
      ftsCid &&
      (existsSync(join(convDir, `${ftsCid}.db`)) || existsSync(join(convDir, `${ftsCid}.pb`)))
    ) {
      targetCid = ftsCid;
    }
  }

  let dbPath = targetCid ? join(convDir, `${targetCid}.db`) : '';
  let pbPath = targetCid ? join(convDir, `${targetCid}.pb`) : '';
  if (!targetCid || (!existsSync(dbPath) && !existsSync(pbPath))) {
    const summariesMap = getLazySummariesMap();
    let candidates = [];
    try {
      const byCid = new Map();
      for (const name of readdirSync(convDir)) {
        const isDb = name.endsWith('.db');
        const isPb = !isDb && name.endsWith('.pb');
        if (!isDb && !isPb) continue;
        const cid = name.slice(0, -3).toLowerCase();
        const full = join(convDir, name);
        let mtimeMs = 0;
        try {
          mtimeMs = statSync(full).mtimeMs || 0;
        } catch {
          // 忽略单文件 stat 异常
        }
        const existing = byCid.get(cid);
        if (!existing) {
          const summary = summariesMap.get(cid);
          byCid.set(cid, {
            cid,
            dbFull: isDb ? full : '',
            pbFull: isPb ? full : '',
            mtimeMs,
            isSubagent: Boolean(summary?.parentConversationId),
          });
        } else {
          if (isDb) existing.dbFull = full;
          if (isPb) existing.pbFull = full;
          if (mtimeMs > existing.mtimeMs) existing.mtimeMs = mtimeMs;
        }
      }
      candidates = Array.from(byCid.values()).sort((a, b) => b.mtimeMs - a.mtimeMs);
    } catch {
      candidates = [];
    }

    const picked = candidates.find((c) => !c.isSubagent) || candidates[0];
    if (picked) {
      targetCid = picked.cid;
      dbPath = picked.dbFull || join(convDir, `${picked.cid}.db`);
      pbPath = picked.pbFull || join(convDir, `${picked.cid}.pb`);
    }
  }

  const hasDbFile = Boolean(dbPath && existsSync(dbPath));
  const hasPbFile = Boolean(pbPath && existsSync(pbPath));
  if (!hasDbFile && !hasPbFile) {
    return {
      found: false,
      runningRootCount,
      runningSubCount,
    };
  }

  if (hasDbFile) {
    const parentLink = readLocalSqliteParentLink(dbPath);
    if (parentLink?.parentConversationId || parentLink?.rootConversationId) {
      const candidateRootId = parentLink.rootConversationId || parentLink.parentConversationId;
      const rootDb = join(convDir, `${candidateRootId}.db`);
      const rootPb = join(convDir, `${candidateRootId}.pb`);
      if (candidateRootId && (existsSync(rootDb) || existsSync(rootPb))) {
        targetCid = candidateRootId;
        dbPath = rootDb;
        pbPath = rootPb;
      }
    }
  } else {
    const summaryParent =
      (lazySummariesMap ? lazySummariesMap.get(targetCid)?.parentConversationId : '') ||
      readLocalSummaryParentId(cliRoot, targetCid);
    if (summaryParent) {
      const rootDb = join(convDir, `${summaryParent}.db`);
      const rootPb = join(convDir, `${summaryParent}.pb`);
      if (existsSync(rootDb) || existsSync(rootPb)) {
        targetCid = summaryParent;
        dbPath = rootDb;
        pbPath = rootPb;
      }
    }
  }

  const walInfo = dbPath ? computeSqliteWalSig(dbPath) : { exists: false, mtimeMs: 0, sig: '' };
  let fallbackMtimeMs = 0;
  let fallbackSigPart = '';
  if (!walInfo.exists || (pbPath && existsSync(pbPath))) {
    const fbParts = [];
    if (pbPath) {
      try {
        const pbSt = statSync(pbPath, { throwIfNoEntry: false });
        if (pbSt) {
          fallbackMtimeMs = Math.max(fallbackMtimeMs, Number(pbSt.mtimeMs || 0));
          fbParts.push(`p:${Math.floor(Number(pbSt.mtimeMs || 0))}:${Number(pbSt.size || 0)}`);
        }
      } catch {
        // 忽略 stat 异常
      }
    }
    const trPath = resolveCliTranscriptPath(cliRoot, targetCid);
    if (trPath) {
      try {
        const trSt = statSync(trPath, { throwIfNoEntry: false });
        if (trSt) {
          fallbackMtimeMs = Math.max(fallbackMtimeMs, Number(trSt.mtimeMs || 0));
          fbParts.push(`t:${Math.floor(Number(trSt.mtimeMs || 0))}:${Number(trSt.size || 0)}`);
        }
      } catch {
        // 忽略 stat 异常
      }
    }
    fallbackSigPart = fbParts.join(',');
  }
  const dbMtimeMs = Math.max(walInfo.mtimeMs || 0, fallbackMtimeMs);
  const targetLower = String(targetCid || '').toLowerCase();
  const targetIsRunning = freshRunningRootIds.includes(targetLower);

  const effectiveDataDir = String(process.env.USAGE_MONITOR_DATA_DIR || '').trim() || DATA_DIR;
  const cliTrajMemoFile = join(effectiveDataDir, 'cli-statusline-traj-memo.json');
  const combinedSig = [walInfo.sig, fallbackSigPart].filter(Boolean).join('~');
  const memoStore = combinedSig ? loadMemoStore(cliTrajMemoFile) : { sessions: {}, otherWaiting: {} };
  const prevSessionMemo = targetLower ? memoStore.sessions[targetLower] || null : null;
  const prevOtherCache = memoStore.otherWaiting || {};
  const nextOtherCache = {};
  let memoDirty = false;

  let otherLocalWaiting = false;
  let checkedOthers = 0;
  for (const runCid of freshRunningRootIds) {
    if (!runCid || runCid === targetLower) continue;
    if (checkedOthers >= 3) break;
    const otherDb = join(convDir, `${runCid}.db`);
    const otherWal = computeSqliteWalSig(otherDb);
    if (!otherWal.exists) continue;
    checkedOthers += 1;
    const prevOther = prevOtherCache[otherDb];
    if (prevOther && prevOther.sig === otherWal.sig && typeof prevOther.waiting === 'boolean') {
      nextOtherCache[otherDb] = prevOther;
      if (prevOther.waiting) {
        otherLocalWaiting = true;
        break;
      }
      continue;
    }
    try {
      const otherTail = readLocalSqliteLiveTail(otherDb, 16);
      let isWaiting = false;
      if (otherTail && Array.isArray(otherTail.steps) && otherTail.steps.length > 0) {
        const otherAct = extractLiveActivity(otherTail.steps, true);
        isWaiting = Boolean(otherAct?.phase === 'waiting' || otherAct?.waitingApproval);
      }
      nextOtherCache[otherDb] = { sig: otherWal.sig, waiting: isWaiting };
      memoDirty = true;
      if (isWaiting) {
        otherLocalWaiting = true;
        break;
      }
    } catch {
      // 忽略单会话读取异常
    }
  }

  const targetMemoKey = combinedSig ? `v3::${targetCid}::${combinedSig}` : '';
  const memoHitComplete =
    !prevSessionMemo?.acc || prevSessionMemo.acc.complete === true;
  if (
    targetMemoKey &&
    memoHitComplete &&
    prevSessionMemo?.targetKey === targetMemoKey &&
    prevSessionMemo?.metrics &&
    typeof prevSessionMemo.metrics === 'object'
  ) {
    if (memoDirty) {
      saveMemoStoreSession(cliTrajMemoFile, targetLower, prevSessionMemo, nextOtherCache);
    }
    const m = prevSessionMemo.metrics;
    if (!m.found) {
      return {
        found: false,
        cascadeId: targetCid,
        dbMtimeMs,
        runningRootCount,
        runningSubCount,
        targetIsRunning,
        targetIsWaiting: Boolean(m.targetIsWaiting),
        targetWaitingApprovalFresh: Boolean(
          m.waitingApproval && dbMtimeMs > 0 && nowMs - dbMtimeMs <= CLI_RUNNING_STALE_MS
        ),
        otherLocalWaiting,
      };
    }
    return {
      found: true,
      cascadeId: targetCid,
      dbMtimeMs,
      stepCount: m.stepCount,
      runningRootCount,
      runningSubCount,
      targetIsRunning,
      targetIsWaiting: Boolean(m.targetIsWaiting),
      targetWaitingApprovalFresh: Boolean(
        m.waitingApproval && dbMtimeMs > 0 && nowMs - dbMtimeMs <= CLI_RUNNING_STALE_MS
      ),
      otherLocalWaiting,
      tps: m.tps,
      avgTps: m.avgTps,
      ttft: m.ttft,
      stepCost: m.stepCost,
      sessionCost: m.sessionCost,
      cacheHitPct: m.cacheHitPct,
      latestPromptTokens: m.latestPromptTokens,
      sessionTokens: m.sessionTokens,
      latestAnomaly: m.latestAnomaly,
      sessionAnomalyCount: m.sessionAnomalyCount,
      latestModelHint: m.latestModelHint,
      hasReportedLimit: m.hasReportedLimit,
      usedPct: m.usedPct,
    };
  }

  let sqliteRes = walInfo.exists
    ? computeSqliteMetricsIncrementally({
        dbPath,
        targetCid,
        prevSessionMemo,
        timeBudgetMs,
      })
    : null;
  if (sqliteRes?.parentConversationId) {
    const rootCid = sqliteRes.rootConversationId || sqliteRes.parentConversationId;
    const rootDb = join(convDir, `${rootCid}.db`);
    const rootPb = join(convDir, `${rootCid}.pb`);
    if (rootCid && rootCid !== targetCid) {
      if (existsSync(rootDb)) {
        const rootLower = String(rootCid).toLowerCase();
        const rootRes = computeSqliteMetricsIncrementally({
          dbPath: rootDb,
          targetCid: rootCid,
          prevSessionMemo: memoStore.sessions[rootLower] || null,
          timeBudgetMs,
        });
        if (rootRes && !rootRes.empty) {
          targetCid = rootCid;
          dbPath = rootDb;
          pbPath = rootPb;
          sqliteRes = rootRes;
        } else if (existsSync(rootPb) || resolveCliTranscriptPath(cliRoot, rootCid)) {
          targetCid = rootCid;
          dbPath = rootDb;
          pbPath = rootPb;
          sqliteRes = null;
        }
      } else if (existsSync(rootPb) || resolveCliTranscriptPath(cliRoot, rootCid)) {
        targetCid = rootCid;
        dbPath = rootDb;
        pbPath = rootPb;
        sqliteRes = null;
      }
    }
  }

  if (sqliteRes && !sqliteRes.empty && sqliteRes.metrics) {
    const m = sqliteRes.metrics;
    const resolvedTargetLower = String(targetCid || '').toLowerCase();
    const resolvedTargetIsRunning = freshRunningRootIds.includes(resolvedTargetLower);
    const resolvedTargetMemoKey =
      resolvedTargetLower === targetLower && sqliteRes.complete ? targetMemoKey : '';
    if (resolvedTargetLower && (resolvedTargetMemoKey || sqliteRes.acc)) {
      saveMemoStoreSession(
        cliTrajMemoFile,
        resolvedTargetLower,
        {
          targetKey: resolvedTargetMemoKey,
          metrics: m,
          acc: sqliteRes.acc || null,
        },
        nextOtherCache
      );
    }
    const targetWaitingApprovalFresh = Boolean(
      m.waitingApproval && dbMtimeMs > 0 && nowMs - dbMtimeMs <= CLI_RUNNING_STALE_MS
    );
    if (!m.found) {
      return {
        found: false,
        cascadeId: targetCid,
        dbMtimeMs,
        runningRootCount,
        runningSubCount,
        targetIsRunning: resolvedTargetIsRunning,
        targetIsWaiting: Boolean(m.targetIsWaiting),
        targetWaitingApprovalFresh,
        otherLocalWaiting,
      };
    }
    return {
      found: true,
      cascadeId: targetCid,
      dbMtimeMs,
      stepCount: m.stepCount,
      runningRootCount,
      runningSubCount,
      targetIsRunning: resolvedTargetIsRunning,
      targetIsWaiting: Boolean(m.targetIsWaiting),
      targetWaitingApprovalFresh,
      otherLocalWaiting,
      tps: m.tps,
      avgTps: m.avgTps,
      ttft: m.ttft,
      stepCost: m.stepCost,
      sessionCost: m.sessionCost,
      cacheHitPct: m.cacheHitPct,
      latestPromptTokens: m.latestPromptTokens,
      sessionTokens: m.sessionTokens,
      latestAnomaly: m.latestAnomaly,
      sessionAnomalyCount: m.sessionAnomalyCount,
      latestModelHint: m.latestModelHint,
      hasReportedLimit: m.hasReportedLimit,
      usedPct: m.usedPct,
    };
  }

  // Fallback for .pb / transcript.jsonl sessions when SQLite DB is absent or empty
  const fallbackTranscriptPath = resolveCliTranscriptPath(cliRoot, targetCid);
  const traj = fallbackTranscriptPath
    ? buildTranscriptFallbackTrajectory(fallbackTranscriptPath, targetCid)
    : null;

  if (!traj || !Array.isArray(traj.steps) || traj.steps.length === 0) {
    if (targetMemoKey) {
      saveMemoStoreSession(
        cliTrajMemoFile,
        targetLower,
        {
          targetKey: targetMemoKey,
          metrics: { found: false, targetIsWaiting: false, waitingApproval: false },
          acc: null,
        },
        nextOtherCache
      );
    }
    return {
      found: false,
      cascadeId: targetCid,
      dbMtimeMs,
      runningRootCount,
      runningSubCount,
      targetIsRunning: freshRunningRootIds.includes(String(targetCid || '').toLowerCase()),
      targetIsWaiting: false,
      targetWaitingApprovalFresh: false,
      otherLocalWaiting,
    };
  }

  const targetLiveAct = extractLiveActivity(traj.steps, true);
  const targetIsWaiting = Boolean(
    targetLiveAct?.phase === 'waiting' || targetLiveAct?.waitingApproval
  );
  const waitingApproval = Boolean(targetLiveAct?.waitingApproval);
  const targetWaitingApprovalFresh = Boolean(
    waitingApproval &&
      dbMtimeMs > 0 &&
      nowMs - dbMtimeMs <= CLI_RUNNING_STALE_MS
  );

  const steps = extractModelSteps(traj.steps, traj.generatorMetadata || []);
  if (steps.length === 0) {
    if (targetMemoKey) {
      saveMemoStoreSession(
        cliTrajMemoFile,
        targetLower,
        {
          targetKey: targetMemoKey,
          metrics: { found: false, targetIsWaiting, waitingApproval },
          acc: null,
        },
        nextOtherCache
      );
    }
    return {
      found: false,
      cascadeId: targetCid,
      dbMtimeMs,
      runningRootCount,
      runningSubCount,
      targetIsRunning,
      targetIsWaiting,
      targetWaitingApprovalFresh,
      otherLocalWaiting,
    };
  }

  const resolveStepModel = createStepModelResolver(new Map());
  let totalInputTokens = 0;
  let totalCacheReadTokens = 0;
  let totalOutputTokens = 0;
  let sessionCostUsd = 0;
  let hasPricedStep = false;
  let latestStepCostUsd = null;
  let latestCacheHitPct = null;
  let latestPromptTokens = null;
  let latestContextTokens = 0;
  let latestLimitTokens = 0;
  let hasReportedLimit = false;
  let latestTtft = null;
  let sessionAnomalyCount = 0;
  let latestAnomaly = null;
  let latestModelHint = '';

  for (const step of steps) {
    const inTok = Math.max(0, Number(step.inputTokens || 0));
    const cacheTok = Math.max(0, Number(step.cacheReadTokens || 0));
    const outTok = Math.max(0, Number(step.outputTokens || 0));
    const promptTok = inTok + cacheTok;

    totalInputTokens += inTok;
    totalCacheReadTokens += cacheTok;
    totalOutputTokens += outTok;

    if (step.anomaly && Number(step.anomaly.count) > 0) {
      sessionAnomalyCount += Number(step.anomaly.count);
    }

    const modelInfo = resolveStepModel(step);
    if (modelInfo?.label || step.modelDisplayName || step.responseModel) {
      latestModelHint = String(
        modelInfo?.label || step.modelDisplayName || step.responseModel || ''
      ).trim();
    }
    const stepUsd = computeStepCost(step, modelInfo?.pricing || null);
    if (stepUsd !== null && Number.isFinite(stepUsd)) {
      sessionCostUsd += stepUsd;
      latestStepCostUsd = stepUsd;
      hasPricedStep = true;
    } else {
      latestStepCostUsd = null;
    }

    if (promptTok > 0) {
      latestCacheHitPct = +((cacheTok / promptTok) * 100).toFixed(1);
    }
    latestPromptTokens = promptTok;
    if (step.isCompactionStep) {
      if (Number(step.estimatedContextTokens || 0) > 0) {
        latestContextTokens = Number(step.estimatedContextTokens);
      }
    } else if (promptTok > 0) {
      latestContextTokens = promptTok + outTok;
    } else if (Number(step.estimatedContextTokens || 0) > 0) {
      latestContextTokens = Number(step.estimatedContextTokens);
    }
    if (Number(step.reportedContextLimitTokens || 0) > 0) {
      latestLimitTokens = Number(step.reportedContextLimitTokens);
      hasReportedLimit = true;
    } else if (!step.isCompactionStep && !hasReportedLimit && Number(step.maxContextBudgetTokens || 0) > 0) {
      latestLimitTokens = Number(step.maxContextBudgetTokens);
    }

    if (!step.isCompactionStep && Number.isFinite(step.ttftSec) && step.ttftSec >= 0) {
      latestTtft = step.ttftSec;
    }
  }

  const lastStep = steps[steps.length - 1];
  if (lastStep?.anomaly && Number(lastStep.anomaly.count) > 0) {
    latestAnomaly = {
      primaryKind: String(lastStep.anomaly.primaryKind || 'error'),
      count: Number(lastStep.anomaly.count),
      severity: lastStep.anomaly.severity === 'danger' ? 'danger' : 'warn',
      totalDelaySec: Number(lastStep.anomaly.totalDelaySec || 0),
    };
  }

  const latestMetricIndex = steps.findLastIndex((step) => !step.isCompactionStep);
  const latestTps = roundMetric(findRecentStepTokPerSec(steps, (step) => speedMetric(step).value, latestMetricIndex));
  const speedSum = summarizeSpeed(steps);
  const ttftSum = summarizeTtft(steps);
  const totalPromptAll = totalInputTokens + totalCacheReadTokens;
  const sessionCacheHitPct =
    totalPromptAll > 0 ? +((totalCacheReadTokens / totalPromptAll) * 100).toFixed(1) : null;

  const resolvedUsedPct =
    latestLimitTokens > 0 && latestContextTokens > 0
      ? Math.min(100, +((latestContextTokens / latestLimitTokens) * 100).toFixed(1))
      : null;
  const computedMetrics = {
    found: true,
    stepCount: steps.length,
    targetIsWaiting,
    waitingApproval,
    tps: latestTps,
    avgTps: speedSum?.avgTokPerSec != null ? +speedSum.avgTokPerSec.toFixed(1) : null,
    ttft: latestTtft ?? ttftSum?.avgSec ?? null,
    stepCost: latestStepCostUsd,
    sessionCost: hasPricedStep ? sessionCostUsd : null,
    cacheHitPct: latestCacheHitPct ?? sessionCacheHitPct,
    latestPromptTokens,
    sessionTokens: totalInputTokens + totalCacheReadTokens + totalOutputTokens,
    latestAnomaly,
    sessionAnomalyCount,
    latestModelHint,
    hasReportedLimit,
    usedPct: resolvedUsedPct,
  };
  if (targetMemoKey) {
    saveMemoStoreSession(
      cliTrajMemoFile,
      targetLower,
      {
        targetKey: targetMemoKey,
        metrics: computedMetrics,
        acc: null,
      },
      nextOtherCache
    );
  }

  return {
    found: true,
    cascadeId: targetCid,
    dbMtimeMs,
    stepCount: computedMetrics.stepCount,
    runningRootCount,
    runningSubCount,
    targetIsRunning,
    targetIsWaiting,
    targetWaitingApprovalFresh,
    otherLocalWaiting,
    tps: computedMetrics.tps,
    avgTps: computedMetrics.avgTps,
    ttft: computedMetrics.ttft,
    stepCost: computedMetrics.stepCost,
    sessionCost: computedMetrics.sessionCost,
    cacheHitPct: computedMetrics.cacheHitPct,
    latestPromptTokens: computedMetrics.latestPromptTokens,
    sessionTokens: computedMetrics.sessionTokens,
    latestAnomaly: computedMetrics.latestAnomaly,
    sessionAnomalyCount: computedMetrics.sessionAnomalyCount,
    latestModelHint: computedMetrics.latestModelHint,
    hasReportedLimit: computedMetrics.hasReportedLimit,
    usedPct: computedMetrics.usedPct,
  };
}

/**
 * 解析通过 `/statusline` 传入 `cli-statusline.mjs` 的命令行参数。
 *
 * @param {string[]} [argv]
 */
export function parseCliStatusLineArgs(argv = []) {
  const out = {
    install: false,
    uninstall: false,
    help: false,
    resetFlags: false,
    slotsRaw: null,
    preset: '',
    showMultiSession: null,
    showAnomaly: null,
    language: '',
    noColor: false,
    style: '',
    json: false,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const raw = String(argv[i] || '').trim();
    if (!raw || raw === '--') continue;
    const eqIdx = raw.indexOf('=');
    const flag = eqIdx > 0 ? raw.slice(0, eqIdx) : raw;
    const readVal = () => {
      if (eqIdx > 0) return raw.slice(eqIdx + 1).trim();
      if (i + 1 < argv.length && !String(argv[i + 1]).startsWith('-')) {
        i += 1;
        return String(argv[i] || '').trim();
      }
      return '';
    };
    if (flag === '--install') out.install = true;
    else if (flag === '--uninstall') out.uninstall = true;
    else if (flag === '--help' || flag === '-h') out.help = true;
    else if (flag === '--reset-flags') out.resetFlags = true;
    else if (flag === '--slots') out.slotsRaw = readVal();
    else if (flag === '--preset') out.preset = readVal().toLowerCase();
    else if (flag === '--style') out.style = normalizeCliStatusLineGaugeStyle(readVal());
    else if (flag === '--json') out.json = true;
    else if (flag === '--multi' || flag === '--show-multi') out.showMultiSession = true;
    else if (flag === '--no-multi' || flag === '--hide-multi') out.showMultiSession = false;
    else if (flag === '--anomaly' || flag === '--show-anomaly') out.showAnomaly = true;
    else if (flag === '--no-anomaly' || flag === '--hide-anomaly') out.showAnomaly = false;
    else if (flag === '--lang') out.language = readVal();
    else if (flag === '--no-color') out.noColor = true;
  }
  return out;
}

export function buildPersistableStatusLineFlags(parsed) {
  const parts = [];
  if (parsed.slotsRaw && parsed.slotsRaw.toLowerCase() !== 'auto') {
    const norm = normalizeCliStatusLineSlots(parsed.slotsRaw);
    if (norm && norm.length > 0) parts.push(`--slots ${norm.join(',')}`);
  } else if (
    parsed.preset &&
    Object.prototype.hasOwnProperty.call(CLI_STATUSLINE_PRESETS, parsed.preset)
  ) {
    parts.push(`--preset ${parsed.preset}`);
  }
  if (parsed.style) parts.push(`--style ${normalizeCliStatusLineGaugeStyle(parsed.style)}`);
  if (parsed.showMultiSession === false) parts.push('--no-multi');
  else if (parsed.showMultiSession === true) parts.push('--multi');
  if (parsed.showAnomaly === false) parts.push('--no-anomaly');
  else if (parsed.showAnomaly === true) parts.push('--anomaly');
  if (parsed.language) parts.push(`--lang ${parsed.language}`);
  if (parsed.noColor) parts.push('--no-color');
  return parts.join(' ');
}

function formatCliStatusLineHelp() {
  return [
    'AGY Monitor - CLI statusLine options:',
    '  --slots <list|auto>         Custom 1-6 slots (e.g. tps,ttft,cache_hit,session_cost,context)',
    '  --preset compact|balanced|full',
    '                              Built-in slot presets (3 / 5 / 6 slots)',
    '  --style pill|bar|compact    Gauge style (24-bit pill / transparent bar / plain text)',
    '  --json                      Output single-line structured JSON snapshot for scripts/prompts',
    '  --multi / --no-multi        Show or hide running sessions indicator',
    '  --anomaly / --no-anomaly    Show or hide latest-step anomaly badge (! 503 / ! 429)',
    '  --lang zh-CN|en-US|auto     Override display language',
    '  --no-color                  Disable ANSI colors',
    '  --install [flags...]        Install into ~/.gemini/antigravity-cli/settings.json',
    '  --uninstall                 Remove managed statusLine from CLI settings',
    `Available slot keys: ${TOPBAR_SLOT_KEYS.join(', ')}`,
  ].join('\n');
}

/**
 * 融合 `stdin` (`StatusLineData`)、本地 CLI SQLite 步骤指标及后台守护快照，生成胶囊上下文。
 */
export function buildMergedCliCapsuleContext({
  stdinData = null,
  localMetrics = null,
  snapshot = null,
  nowMs = Date.now(),
} = {}) {
  const agentState = String(stdinData?.agent_state || '').trim().toLowerCase();
  const stdinIsWaiting =
    agentState.includes('wait') ||
    agentState.includes('approv') ||
    agentState.includes('confirm') ||
    agentState.includes('permission') ||
    agentState.includes('consent') ||
    agentState.includes('review') ||
    agentState === 'ask' ||
    agentState === 'pending_user' ||
    Boolean(
      stdinData?.waiting_for_approval ||
        stdinData?.awaiting_approval ||
        stdinData?.has_pending_approval
    );
  const stdinIsRunning =
    !stdinIsWaiting &&
    (agentState === 'running' ||
      agentState === 'streaming' ||
      agentState === 'executing' ||
      agentState === 'thinking' ||
      agentState === 'working' ||
      agentState === 'tool_use' ||
      agentState === 'tool_executing' ||
      agentState === 'generating');

  const stdinSubagents = Array.isArray(stdinData?.subagents)
    ? stdinData.subagents.filter((s) => {
        const st = String(s?.state || s?.status || '').toUpperCase();
        return !st.includes('KILLED') && !st.includes('DONE') && !st.includes('COMPLETED');
      }).length
    : 0;

  const snapAgeMs =
    snapshot && Number.isFinite(Number(snapshot.updatedAtMs))
      ? Math.max(0, nowMs - Number(snapshot.updatedAtMs))
      : Infinity;
  const snapLiveFresh = snapAgeMs <= SNAPSHOT_LIVE_RUNNING_TTL_MS;

  const baseRunning = snapLiveFresh
    ? Math.max(0, Number(snapshot?.runningCount || 0))
    : Math.max(0, Number(localMetrics?.runningRootCount || 0));
  const localActiveRunning =
    stdinIsRunning ||
    stdinIsWaiting ||
    Boolean(localMetrics?.targetIsRunning) ||
    Boolean(localMetrics?.targetWaitingApprovalFresh);
  const runningCount = localActiveRunning ? Math.max(1, baseRunning) : baseRunning;

  const baseSubRunning = snapLiveFresh
    ? Math.max(0, Number(snapshot?.runningSubCount || 0))
    : Math.max(0, Number(localMetrics?.runningSubCount || 0));
  const runningSubCount = Math.max(stdinSubagents, baseSubRunning);

  const localTargetWaiting = Boolean(
    localMetrics?.targetWaitingApprovalFresh ||
      (localMetrics?.targetIsWaiting && localActiveRunning)
  );
  const localOtherWaiting = Boolean(localMetrics?.otherLocalWaiting);
  const localCidLower = String(localMetrics?.cascadeId || '').toLowerCase();
  const localDbNewerThanSnap =
    Number(localMetrics?.dbMtimeMs || 0) > Number(snapshot?.updatedAtMs || 0);
  let snapHasWaiting = false;
  if (snapLiveFresh) {
    if (
      Array.isArray(snapshot?.waitingCascadeIds) &&
      localCidLower &&
      localMetrics?.found &&
      localDbNewerThanSnap
    ) {
      // 本地 SQLite WAL 更新晚于桌面端快照时，当前 CLI 会话以本地 WAL 为准（恢复运行秒变绿），同时保留桌面端其他会话的等待态
      snapHasWaiting = snapshot.waitingCascadeIds.some(
        (id) => String(id || '').toLowerCase() && String(id || '').toLowerCase() !== localCidLower
      );
    } else {
      snapHasWaiting = Boolean(snapshot?.hasWaiting);
    }
  }
  const hasWaiting = stdinIsWaiting || localTargetWaiting || localOtherWaiting || snapHasWaiting;

  const targetCid = String(
    localMetrics?.cascadeId ||
      stdinData?.cascade_id ||
      stdinData?.conversation_id ||
      stdinData?.session_id ||
      ''
  ).toLowerCase();
  const activeConversation = snapshot?.activeConversation;
  const snapActive =
    snapLiveFresh &&
    activeConversation &&
    (!targetCid || String(activeConversation.cascadeId || '').toLowerCase() === targetCid)
      ? activeConversation
      : null;
  const stdinUsedPct = stdinData?.context_window?.used_percentage;
  // 优先采用本地轨迹里语言服务器官方上报的有效压缩上限（如 512k 压缩线），
  // 避免 agy stdin 按模型物理上限（如 1M）算出的占比和桌面端监控面板脱节
  const usedPct =
    localMetrics?.hasReportedLimit && localMetrics?.usedPct != null
      ? localMetrics.usedPct
      : stdinUsedPct != null && Number.isFinite(Number(stdinUsedPct))
        ? Math.max(0, Math.min(100, Number(stdinUsedPct)))
        : localMetrics?.usedPct ?? snapActive?.usedPct ?? null;

  const stdinTotalUsd = stdinData?.cost?.total_usd;
  const sessionCost =
    localMetrics?.sessionCost != null
      ? localMetrics.sessionCost
      : stdinTotalUsd != null && Number.isFinite(Number(stdinTotalUsd))
        ? Number(stdinTotalUsd)
        : null;

  const stdinInTok = Number(stdinData?.context_window?.total_input_tokens);
  const stdinOutTok = Number(stdinData?.context_window?.total_output_tokens);
  const stdinSessionTokens =
    Number.isFinite(stdinInTok) || Number.isFinite(stdinOutTok)
      ? Math.max(0, (Number.isFinite(stdinInTok) ? stdinInTok : 0) + (Number.isFinite(stdinOutTok) ? stdinOutTok : 0))
      : null;

  const snapTps = localMetrics?.found && localDbNewerThanSnap
    ? null
    : snapActive?.latestTokPerSec ?? snapActive?.lastKnownTokPerSec ?? null;

  const hasTelemetry = Boolean(
    stdinData || localMetrics?.found || snapActive
  );
  const resolvedStepCount =
    localMetrics?.found && localMetrics?.stepCount != null && Number.isFinite(Number(localMetrics.stepCount))
      ? Number(localMetrics.stepCount)
      : snapActive?.stepCount != null
        ? Number(snapActive.stepCount)
        : stdinData
          ? 0
          : undefined;

  return {
    hasTelemetry,
    stepCount: resolvedStepCount,
    isRunning: stdinIsRunning || stdinIsWaiting,
    hasWaiting,
    runningCount,
    runningSubCount,
    usedPct,
    tps: localMetrics?.tps ?? snapTps,
    avgTps: localMetrics?.avgTps ?? snapActive?.avgTokPerSec ?? null,
    ttft: localMetrics?.ttft ?? snapActive?.latestTtftSec ?? null,
    stepCost: localMetrics?.stepCost ?? snapActive?.latestStepCostUsd ?? null,
    sessionCost: sessionCost ?? snapActive?.sessionCostUsd ?? null,
    cacheHitPct: localMetrics?.cacheHitPct ?? snapActive?.latestCacheHitPct ?? null,
    latestPromptTokens: localMetrics?.latestPromptTokens ?? snapActive?.latestPromptTokens ?? null,
    sessionTokens:
      localMetrics?.sessionTokens ?? stdinSessionTokens ?? snapActive?.totalTokens ?? null,
    latestAnomaly: localMetrics?.latestAnomaly ?? snapActive?.latestAnomaly ?? null,
    sessionAnomalyCount:
      localMetrics?.sessionAnomalyCount ?? snapActive?.sessionAnomalyCount ?? 0,
  };
}

export async function runCliStatusLineMain(argv = process.argv.slice(2)) {
  const cliArgs = parseCliStatusLineArgs(argv);
  if (cliArgs.help) {
    process.stdout.write(`${formatCliStatusLineHelp()}\n`);
    return;
  }
  if (cliArgs.install) {
    const extraFlags = buildPersistableStatusLineFlags(cliArgs);
    const res = ensureCliStatusLineConfigured({
      enabled: true,
      extraFlags,
      preserveManagedFlags: !cliArgs.resetFlags && !extraFlags && cliArgs.slotsRaw !== 'auto',
    });
    process.stdout.write(`${JSON.stringify(res)}\n`);
    return;
  }
  if (cliArgs.uninstall) {
    const res = ensureCliStatusLineConfigured({ enabled: false });
    process.stdout.write(`${JSON.stringify(res)}\n`);
    return;
  }

  const settings = loadSettings();
  if (settings?.enableCliStatusLine === false) {
    return;
  }

  const stdinData = await readStdinJsonWithTimeout(220);
  const nowMs = Date.now();
  const geminiBase =
    String(process.env.ANTIGRAVITY_GEMINI_DIR || '').trim() || join(homedir(), '.gemini');
  const cliRoot = join(geminiBase, 'antigravity-cli');

  const localMetrics = resolveCliLocalSessionMetrics({
    cliRoot,
    stdinData,
    nowMs,
  });
  const snapshot = loadFreshestCliStatusSnapshot(geminiBase);
  const slotCtx = buildMergedCliCapsuleContext({
    stdinData,
    localMetrics,
    snapshot,
    nowMs,
  });

  const terminalWidth = Number(stdinData?.terminal_width);
  let modelDisplayName = String(
    stdinData?.model?.display_name || stdinData?.model?.id || ''
  ).trim();
  if (!modelDisplayName && terminalWidth > 0) {
    const cliSettingsObj = loadJson(join(cliRoot, 'settings.json'), null);
    if (cliSettingsObj && typeof cliSettingsObj.model === 'string') {
      modelDisplayName = cliSettingsObj.model.trim();
    }
  }

  const useColor =
    !cliArgs.noColor &&
    (!Object.prototype.hasOwnProperty.call(process.env, 'NO_COLOR') ||
      String(process.env.NO_COLOR || '') === '');

  let effectiveSlots = null;
  if (cliArgs.slotsRaw !== null) {
    effectiveSlots =
      cliArgs.slotsRaw.toLowerCase() === 'auto'
        ? resolveEffectiveCliStatusLineSlots(settings)
        : normalizeCliStatusLineSlots(cliArgs.slotsRaw) ||
          resolveEffectiveCliStatusLineSlots(settings);
  } else if (
    cliArgs.preset &&
    Object.prototype.hasOwnProperty.call(CLI_STATUSLINE_PRESETS, cliArgs.preset)
  ) {
    effectiveSlots = [...CLI_STATUSLINE_PRESETS[cliArgs.preset]];
  } else {
    effectiveSlots = resolveEffectiveCliStatusLineSlots(settings);
  }

  if (cliArgs.json) {
    const jsonPayload = buildCliJsonStatusOutput(slotCtx, {
      modelDisplayName,
      modelEffort: typeof stdinData?.model?.effort === 'string' ? stdinData.model.effort : '',
      cycleMode: typeof stdinData?.cycle_mode === 'string' ? stdinData.cycle_mode : '',
      nowMs,
    });
    process.stdout.write(`${JSON.stringify(jsonPayload)}\n`);
    return;
  }

  const line = formatCliStatusLineCapsule(slotCtx, {
    slots: effectiveSlots,
    gaugeStyle: cliArgs.style || undefined,
    showMultiSession:
      cliArgs.showMultiSession !== null
        ? cliArgs.showMultiSession
        : settings?.showTopbarMultiSession !== false,
    showAnomaly: cliArgs.showAnomaly !== null ? cliArgs.showAnomaly : true,
    language: cliArgs.language || settings?.language,
    color: useColor,
    terminalWidth: Number.isFinite(terminalWidth) && terminalWidth > 0 ? terminalWidth : 0,
    cycleMode: typeof stdinData?.cycle_mode === 'string' ? stdinData.cycle_mode : '',
    modelDisplayName,
    modelEffort: typeof stdinData?.model?.effort === 'string' ? stdinData.model.effort : '',
    vimMode: typeof stdinData?.vim?.mode === 'string' ? stdinData.vim.mode : '',
  });

  if (line) {
    process.stdout.write(`${line}\n`);
  }
}

const invokedPath = process.argv[1] ? resolve(process.argv[1]) : '';
const isDirectEntry =
  (invokedPath && invokedPath === fileURLToPath(import.meta.url)) ||
  import.meta.url.endsWith('#autorun');
if (isDirectEntry) {
  runCliStatusLineMain().catch(() => {
    // 严格保证静默退出 0，绝不触发 CLI 连续 30 次失败熔断器
    process.exitCode = 0;
  });
}
