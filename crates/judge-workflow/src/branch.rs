#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
/// Empty strings do not supply branch names, Git identities or timestamps.
pub fn required_text(value: Option<&str>) -> (field: Option<&str>)
    ensures match value {
        Some(v) => field == if v@.len() > 0 { Some(v) } else { None },
        None => field.is_none(),
    },
{
    match value { Some(v) if !v.is_empty() => Some(v), _ => None }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::verified_branch::{self, ObservationFailure, SourceKind};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use time::{OffsetDateTime, format_description::well_known::Rfc3339};
#[cfg(not(verus_keep_ghost))]
fn text<'a>(v: &'a Value, k: &str) -> Result<&'a str, String> {
    required_text(v[k].as_str()).ok_or_else(|| format!("E_BRANCH_CONTEXT: missing {k}"))
}
#[cfg(not(verus_keep_ghost))]
fn moment(v: &Value, k: &str) -> Result<OffsetDateTime, String> {
    let d = OffsetDateTime::parse(text(v, k)?, &Rfc3339)
        .map_err(|e| format!("E_BRANCH_CONTEXT: {k}: {e}"))?;
    if !verified_branch::is_utc_offset(d.offset().whole_seconds()) {
        return Err("E_BRANCH_CONTEXT: time must be UTC".into());
    }
    Ok(d)
}
/// Registered observation freshness, shared with the local round producer.
/// The caller supplies the observation; this predicate never reads a clock.
#[cfg(not(verus_keep_ghost))]
pub fn observation_age(ctx: &Value, w: &Value) -> Result<time::Duration, String> {
    observed_age(ctx, w).map_err(|failure| failure.message)
}
#[cfg(not(verus_keep_ghost))]
struct AgeFailure {
    reason: ObservationFailure,
    message: String,
}
#[cfg(not(verus_keep_ghost))]
impl From<String> for AgeFailure {
    fn from(message: String) -> Self {
        Self {
            reason: ObservationFailure::Invalid,
            message,
        }
    }
}
#[cfg(not(verus_keep_ghost))]
fn observed_age(ctx: &Value, w: &Value) -> Result<time::Duration, AgeFailure> {
    age_at(ctx, w, moment(ctx, "observed_at")?)
}
/// Check the local context producer's original timestamps with the same policy as the judge.
#[cfg(not(verus_keep_ghost))]
pub fn check_observation_age(input: impl std::io::Read) -> Result<(), (u8, String)> {
    let request: Value = serde_json::from_reader(input).map_err(|error| {
        (
            verified_branch::observation_exit(ObservationFailure::Invalid),
            format!("E_BRANCH_CONTEXT: invalid observation request: {error}"),
        )
    })?;
    observed_age(&request["context"], &request["workflow"])
        .map(|_| ())
        .map_err(|failure| {
            (
                verified_branch::observation_exit(failure.reason),
                failure.message,
            )
        })
}
/// Admission can observe now without changing the original common context.
#[cfg(not(verus_keep_ghost))]
pub fn current_observation_age(
    ctx: &Value,
    w: &Value,
    observation: &Value,
) -> Result<time::Duration, String> {
    let nanos = observation["unix_timestamp_nanos"]
        .as_str()
        .ok_or("E_BRANCH_CONTEXT: current observation missing")?
        .parse()
        .map_err(|_| "E_BRANCH_CONTEXT: invalid current observation")?;
    let current = OffsetDateTime::from_unix_timestamp_nanos(nanos).map_err(|e| e.to_string())?;
    let original = moment(ctx, "observed_at")?;
    if !verified_branch::current_observation_allowed(nanos, original.unix_timestamp_nanos()) {
        return Err("E_BRANCH_CONTEXT: current observation precedes original production".into());
    }
    age_at(ctx, w, current).map_err(|failure| failure.message)
}
#[cfg(not(verus_keep_ghost))]
fn age_at(ctx: &Value, w: &Value, observed: OffsetDateTime) -> Result<time::Duration, AgeFailure> {
    let age = observed - moment(ctx, "branch_started_at")?;
    let age_ns = verified_branch::checked_age_ns(age.whole_nanoseconds()).map_err(|reason| {
        match reason {
            verified_branch::AgeError::Negative => "E_BRANCH_CONTEXT: negative age",
            verified_branch::AgeError::OutOfRange => {
                "E_BRANCH_CONTEXT: age exceeds supported range"
            }
        }
        .to_string()
    })?;
    let hours = w["staleness"]["max_age_hours"]
        .as_f64()
        .filter(|v| v.is_finite() && *v >= 0.0)
        .ok_or_else(|| "E_BRANCH_CONTEXT: invalid age threshold".to_string())?;
    let threshold_ns = hours * 3_600_000_000_000.0;
    // The JSON number is an external input. Normalize it once at the adapter
    // boundary; the admission decision itself is the proved Verus predicate.
    let max_age_ns = if threshold_ns >= u64::MAX as f64 {
        u64::MAX
    } else {
        threshold_ns as u64
    };
    if !verified_branch::age_within_limit(age_ns, max_age_ns) {
        return Err(AgeFailure {
            reason: ObservationFailure::Stale,
            message: format!("E_BRANCH_STALE: age_ns={}", age_ns),
        });
    }
    Ok(age)
}
/// The CI detector owns successful PR and merge-source resolution. Bind its retained
/// observation to this full context and to the original native target push.
#[cfg(not(verus_keep_ghost))]
pub fn landed_admission(
    ctx: &Value,
    context_digest: &str,
    target: &str,
    report: &Value,
    payload: &Value,
) -> Result<Option<Value>, String> {
    let detection = &report["detection"];
    let observation = &detection["worktree_observation"];
    let admission = &observation["pull_admission"];
    if admission.is_null() {
        return Ok(None);
    }
    let matches_range = |value: &Value| {
        value["event"] == "push"
            && value["source"] == "push-before-after"
            && value["base"] == ctx["base"]
            && value["candidate"] == ctx["candidate"]
            && value["event_head"] == ctx["candidate"]
    };
    let origin = &observation["origin"];
    let range = &admission["range"];
    if report["schema"] != "chrono-ci-inputs/v1"
        || report["initial"] != false
        || !matches_range(report)
        || !matches_range(detection)
        || report["full_context"]["semantic_digest"] != context_digest
        || payload["ref"] != format!("refs/heads/{target}")
        || admission["target_ref"] != target
        || ["pull_number", "run", "attempt"]
            .iter()
            .any(|key| admission[key].as_u64().is_none_or(|n| n == 0))
        || ["base", "candidate"]
            .iter()
            .any(|key| range[key].as_str().is_none_or(str::is_empty))
        || admission["head"].as_str().is_none_or(str::is_empty)
        || payload["before"] != ctx["base"]
        || payload["after"] != ctx["candidate"]
        || ["created", "deleted", "forced"]
            .iter()
            .any(|key| payload[key] != false)
        || observation["observed_at"] != ctx["observed_at"]
        || ["branch_ref", "fork_point", "branch_started_at", "run_kind"]
            .iter()
            .any(|key| origin[key].as_str().is_none() || origin[key] != ctx[key])
    {
        return Err(
            "E_BRANCH_CONTEXT: landed source differs from native push or bound context".into(),
        );
    }
    if !verified_branch::ordered_admission(
        moment(ctx, "branch_started_at")?.unix_timestamp_nanos(),
        moment(range, "observed_at")?.unix_timestamp_nanos(),
        moment(ctx, "observed_at")?.unix_timestamp_nanos(),
    ) {
        return Err(
            "E_BRANCH_CONTEXT: original PR observation falls outside the worktree and landing"
                .into(),
        );
    }
    Ok(Some(admission.clone()))
}

/// Evidence selected by the detector and replayed from the actual native run.
#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(crate) struct NativeRound {
    pub landing: Option<Value>,
    pub published: bool,
}

#[cfg(not(verus_keep_ghost))]
pub fn published_round(
    ctx: &Value,
    digest: &str,
    target: &str,
    report: &Value,
    payload: &Value,
    parents: &[String],
) -> Result<(), String> {
    let publication = &ctx["github_branch_publication"];
    let detection = &report["detection"];
    let run = &report["native_run"];
    let observation = &detection["worktree_observation"];
    let origin = &observation["origin"];
    let invalid = "E_BRANCH_CONTEXT: published branch differs from the bound native run";
    if report["schema"] != "chrono-ci-inputs/v1"
        || report["initial"] != false
        || detection["schema"] != "chrono-ci-detection/v2"
        || detection["initial"] != false
        || report["full_context"]["semantic_digest"] != digest
        || report["base"] != ctx["base"]
        || report["candidate"] != ctx["candidate"]
        || ["event", "source", "base", "candidate", "event_head"]
            .iter()
            .any(|k| report[k].as_str().is_none_or(str::is_empty) || report[k] != detection[k])
        || detection["repository"].as_str().is_none_or(str::is_empty)
        || detection["repository"] != publication["target_repository"]
        || payload["repository"]["full_name"] != detection["repository"]
        || !same_native_run(run, detection)
    {
        return Err(
            "E_BRANCH_CONTEXT: native detection differs from the checked range, repository or run"
                .into(),
        );
    }
    if !publication.is_object()
        || origin["publication"] != *publication
        || origin["source_context_sha256"] != crate::wire::digest(publication)?
        || observation["observed_at"] != ctx["observed_at"]
        || ctx["run_kind"] != "integration"
        || ["branch_ref", "fork_point", "branch_started_at", "run_kind"]
            .iter()
            .any(|k| origin[k].as_str().is_none_or(str::is_empty) || origin[k] != ctx[k])
        || publication["source_ref"] != ctx["branch_ref"]
        || publication["target_ref"] != target
        || (publication["source_ref"] == target
            && publication["repository"] == publication["target_repository"])
        || publication["published_at"] != ctx["branch_started_at"]
        || publication["first_remote_commit"] != origin["source_head"]
        || ["repository", "first_remote_commit", "target_commit"]
            .iter()
            .any(|k| publication[k].as_str().is_none_or(str::is_empty))
        || ["publication_activity", "target_activity"]
            .iter()
            .any(|k| publication[k].as_u64().is_none_or(|id| id == 0))
    {
        return Err(
            "E_BRANCH_CONTEXT: detector's publication differs from its original branch and target"
                .into(),
        );
    }
    match (report["event"].as_str(), report["source"].as_str()) {
        (Some("pull_request"), Some("pr-workflow-merge-tree")) => {
            let pr = &payload["pull_request"];
            let [base, source] = parents else {
                return Err(invalid.into());
            };
            if pr["number"].as_u64().is_none_or(|id| id == 0)
                || pr["head"]["ref"] != ctx["branch_ref"]
                || pr["head"]["repo"]["full_name"] != publication["repository"]
                || pr["base"]["ref"] != target
                || pr["base"]["repo"]["full_name"] != publication["target_repository"]
                || pr["head"]["sha"] != *source
                || report["event_head"] != *source
                || report["base"] != *base
                || !observation["pull_admission"].is_null()
            {
                return Err(invalid.into());
            }
        }
        (Some("push"), Some("push-before-after")) => {
            let admission = landed_admission(ctx, digest, target, report, payload)?
                .ok_or("E_BRANCH_CONTEXT: accepted published PR is missing from the landing")?;
            check_landed_parents(parents, ctx, &admission)?;
        }
        _ => return Err(invalid.into()),
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn same_native_run(run: &Value, detection: &Value) -> bool {
    run["repository"] == detection["repository"]
        && run["run_id"] == detection["run_id"]
        && detection["run_id"].as_u64().is_some_and(|id| id > 0)
        && matches!((detection["run_attempt"].as_u64(),run["run_attempt"].as_u64()),
                    (Some(detector),Some(job)) if detector > 0 && detector <= job)
}

#[cfg(not(verus_keep_ghost))]
fn check_landed_parents(parents: &[String], ctx: &Value, admission: &Value) -> Result<(), String> {
    match parents {
        [before] if ctx["base"] == *before => Ok(()),
        [before, source] if ctx["base"] == *before && admission["head"] == *source => Ok(()),
        _ => Err(
            "E_BRANCH_CONTEXT: landed parents differ from the accepted PR source or push base"
                .into(),
        ),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn native_round(
    req: &crate::wire::Request,
    reader: &facts::Reader,
    ctx: &Value,
    workflow: &Value,
) -> Result<NativeRound, String> {
    let prep = &req.observations["preparation"]["result"];
    let evidence = &prep["evidence"];
    let published = ctx.get("github_branch_publication").is_some();
    let landing = evidence["event"] == "push" && evidence["source"] == "push-before-after";
    if prep["source"] != "ci" || (!landing && !published) {
        return if published {
            Err("E_BRANCH_CONTEXT: published branch requires native CI preparation".into())
        } else {
            Ok(NativeRound::default())
        };
    }
    let original = |reference: &Value| -> Result<Value, String> {
        let raw: String =
            req.artifact(json!({"operation":"read-original","original":reference}))?;
        req.decode(raw.as_bytes())
    };
    let report =
        original(&json!({"path":evidence["report_path"],"sha256":evidence["report_sha256"]}))?;
    let payload = original(&evidence["payload"])?;
    let target = text(workflow, "target_branch")?;
    if evidence["event"] != report["event"] || evidence["source"] != report["source"] {
        return Err("E_BRANCH_CONTEXT: native event differs from its report".into());
    }
    let admission = if landing {
        landed_admission(ctx, &req.context.sha256, target, &report, &payload)?
    } else {
        None
    };
    if published || admission.is_some() {
        let parents: Vec<String> =
            reader.call(json!({"op":"parents","commit":req.candidate.commit}))?;
        if published {
            published_round(
                ctx,
                &req.context.sha256,
                target,
                &report,
                &payload,
                &parents,
            )?;
        } else if let Some(admission) = &admission {
            check_landed_parents(&parents, ctx, admission)?;
        }
    }
    Ok(NativeRound {
        landing: admission,
        published,
    })
}

/// Fixed Git/context inputs only. No branch discovery, wall clock or commit-date inference.
#[cfg(not(verus_keep_ghost))]
pub fn branch(root: &Path, candidate: &str, ctx: &Value, w: &Value) -> Result<Value, String> {
    let reader = facts::Reader::legacy(root)?;
    let result = with_reader(&reader, candidate, ctx, w, &NativeRound::default());
    reader.finish()?;
    result
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn with_reader(
    reader: &facts::Reader,
    candidate: &str,
    ctx: &Value,
    w: &Value,
    round: &NativeRound,
) -> Result<Value, String> {
    let admission = round.landing.as_ref();
    let dev = text(ctx, "dev_tip")?;
    let fork = text(ctx, "fork_point")?;
    for oid in [candidate, dev, fork] {
        reader
            .verify_oid(oid)
            .map_err(|e| format!("E_HISTORY_MISSING: {e}"))?;
    }
    if !verified_branch::context_field_matches(ctx["base"].as_str(), dev) {
        return Err("E_BRANCH_CONTEXT: base/dev mismatch".into());
    }
    let source = text(ctx, "branch_ref")?;
    reader
        .call::<()>(json!({"op":"check-branch-name","branch":source}))
        .map_err(|e| format!("E_BRANCH_CONTEXT: invalid Git branch name: {e}"))?;
    let feature_prefix = text(w, "feature_prefix")?;
    let integration_prefix = text(w, "integration_prefix")?;
    let feature_matches = source
        .strip_prefix(feature_prefix)
        .is_some_and(|tail| !tail.is_empty());
    let integration_matches = source
        .strip_prefix(integration_prefix)
        .is_some_and(|tail| !tail.is_empty());
    let kind = verified_branch::integration_source(
        feature_matches,
        integration_matches,
        source == text(w, "target_branch")?,
        ctx.get("github_branch_publication").is_some(),
        round.published,
    )
    .ok_or("E_BRANCH_CONTEXT: missing or ambiguous registered source branch")?;
    let kind_name = match kind {
        SourceKind::Feature => "feature",
        SourceKind::Integration => "integration",
    };
    let observed = match admission {
        Some(pr) => moment(&pr["range"], "observed_at")?,
        None => moment(ctx, "observed_at")?,
    };
    let age = age_at(ctx, w, observed).map_err(|failure| failure.message)?;
    let boundaries: Vec<String> = reader.call(json!({"op":"shallow-boundaries"}))?;
    let behind = history_distance(
        dev,
        candidate,
        fork,
        &boundaries,
        admission,
        round.published,
        |request| reader.call(request),
    )?;
    let count = w["staleness"]["max_behind_commits"]
        .as_f64()
        .filter(|v| v.is_finite() && *v >= 0.0)
        .ok_or("E_BRANCH_CONTEXT: invalid count threshold")?;
    // The JSON/floating-point threshold is an external input adapter. Once
    // validated and normalized, the admission decision is owned by Verus.
    let max_behind = count as usize;
    if !verified_branch::commit_count_within_limit(behind, max_behind) {
        return Err(format!(
            "E_BRANCH_STALE: behind={behind}; age_ns={}",
            age.whole_nanoseconds()
        ));
    }
    let mut state = json!({"kind":kind_name,"branch_ref":source,"fork_point":fork,"behind_commits":behind,"age_seconds":age.as_seconds_f64(),"branch_started_at":ctx["branch_started_at"],"observed_at":ctx["observed_at"]});
    if round.published {
        state["source"] = json!("github-branch-publication");
    }
    if let Some(pr) = admission {
        state["pull_admission"] = pr.clone();
    }
    Ok(state)
}

/// Keep publication provenance separate from freshness of the checked native tree.
/// `native_publication` is set only after `published_round` binds the original
/// report, event, base, source head and merge parents. Local worktrees continue
/// to measure from their start fork. Both paths retain all history checks.
#[cfg(not(verus_keep_ghost))]
pub fn history_distance(
    dev: &str,
    candidate: &str,
    fork: &str,
    boundaries: &[String],
    admission: Option<&Value>,
    native_publication: bool,
    mut query: impl FnMut(Value) -> Result<usize, String>,
) -> Result<usize, String> {
    let mut difference = |include: &str, exclude: &str| {
        query(json!({"op":"reachable-difference-count", "include":include, "exclude":exclude}))
    };
    let mut contains = |tip: &str, commit: &str| difference(commit, tip).map(|count| count == 0);
    for boundary in boundaries {
        if verified_branch::truncates_branch_history(
            contains(dev, boundary)?,
            contains(candidate, boundary)?,
            contains(fork, boundary)?,
        ) {
            return Err("E_HISTORY_MISSING: truncated ancestry beyond fork".into());
        }
    }
    if !verified_branch::fork_is_common(contains(dev, fork)?, contains(candidate, fork)?) {
        return Err("E_BRANCH_CONTEXT: fork is not a common ancestor".into());
    }
    let freshness_base = if let Some(pr) = admission {
        let original_base = text(&pr["range"], "base")?;
        if !contains(dev, original_base)? {
            return Err(
                "E_BRANCH_CONTEXT: original PR base is outside the landed target history".into(),
            );
        }
        if !contains(original_base, fork)? {
            return Err(
                "E_BRANCH_CONTEXT: worktree fork is outside the original PR base history".into(),
            );
        }
        original_base
    } else {
        dev
    };
    let freshness_tip = if native_publication { candidate } else { fork };
    difference(freshness_base, freshness_tip)
}
