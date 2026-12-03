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
use std::{collections::BTreeSet, path::Path};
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
    age_at(ctx, w, moment(ctx, "observed_at")?, false)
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
    age_at(ctx, w, current, false).map_err(|failure| failure.message)
}
#[cfg(not(verus_keep_ghost))]
fn age_at(
    ctx: &Value,
    w: &Value,
    observed: OffsetDateTime,
    landed: bool,
) -> Result<time::Duration, AgeFailure> {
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
    if !verified_branch::admitted_freshness(
        landed,
        verified_branch::age_within_limit(age_ns, max_age_ns),
    ) {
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
pub fn landed_origin(
    ctx: &Value,
    context_digest: &str,
    target: &str,
    report: &Value,
    payload: &Value,
) -> Result<Option<String>, String> {
    let detection = &report["detection"];
    let observation = &detection["worktree_observation"];
    if observation.is_null() {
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
    if report["schema"] != "chrono-ci-inputs/v1"
        || report["initial"] != false
        || !matches_range(report)
        || !matches_range(detection)
        || report["full_context"]["semantic_digest"] != context_digest
        || payload["ref"] != format!("refs/heads/{target}")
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
    Ok(Some(text(origin, "source_head")?.to_owned()))
}

#[cfg(not(verus_keep_ghost))]
pub fn accepted_landing(
    req: &crate::wire::Request,
    reader: &facts::Reader,
    ctx: &Value,
    workflow: &Value,
) -> Result<bool, String> {
    let prep = &req.observations["preparation"]["result"];
    let evidence = &prep["evidence"];
    if prep["source"] != "ci"
        || evidence["event"] != "push"
        || evidence["source"] != "push-before-after"
    {
        return Ok(false);
    }
    let original = |reference: &Value| -> Result<Value, String> {
        let raw: String =
            req.artifact(json!({"operation":"read-original","original":reference}))?;
        req.decode(raw.as_bytes())
    };
    let report =
        original(&json!({"path":evidence["report_path"],"sha256":evidence["report_sha256"]}))?;
    let payload = original(&evidence["payload"])?;
    let Some(origin) = landed_origin(
        ctx,
        &req.context.sha256,
        text(workflow, "target_branch")?,
        &report,
        &payload,
    )?
    else {
        return Ok(false);
    };
    let parents: Vec<String> =
        reader.call(json!({"op":"parents","commit":req.candidate.commit}))?;
    let [first, source] = parents.as_slice() else {
        return Err("E_BRANCH_CONTEXT: landed source requires two merge parents".into());
    };
    if first != &req.base.commit {
        return Err("E_BRANCH_CONTEXT: landed first parent differs from the push base".into());
    }
    if source != &origin {
        // A branch may have advanced since its portable origin was produced.
        let ancestors: BTreeSet<String> = reader.call(json!({"op":"ancestors","commit":source}))?;
        if !ancestors.contains(&origin) {
            return Err(
                "E_BRANCH_CONTEXT: landed second parent does not contain the original source"
                    .into(),
            );
        }
    }
    Ok(true)
}

/// Fixed Git/context inputs only. No branch discovery, wall clock or commit-date inference.
#[cfg(not(verus_keep_ghost))]
pub fn branch(root: &Path, candidate: &str, ctx: &Value, w: &Value) -> Result<Value, String> {
    let reader = facts::Reader::legacy(root)?;
    let result = with_reader(&reader, candidate, ctx, w, false);
    reader.finish()?;
    result
}
#[cfg(not(verus_keep_ghost))]
pub fn with_reader(
    reader: &facts::Reader,
    candidate: &str,
    ctx: &Value,
    w: &Value,
    landed: bool,
) -> Result<Value, String> {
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
    let kind = verified_branch::select_source_kind(
        feature_matches,
        integration_matches,
        source == text(w, "target_branch")?,
    )
    .ok_or("E_BRANCH_CONTEXT: missing or ambiguous registered source branch")?;
    let kind_name = match kind {
        SourceKind::Feature => "feature",
        SourceKind::Integration => "integration",
    };
    let age =
        age_at(ctx, w, moment(ctx, "observed_at")?, landed).map_err(|failure| failure.message)?;
    let dev_ancestors = reader.call::<BTreeSet<String>>(json!({"op":"ancestors","commit":dev}))?;
    let branch_ancestors =
        reader.call::<BTreeSet<String>>(json!({"op":"ancestors","commit":candidate}))?;
    // Shallow boundaries are acceptable only at/before the proven fork. Any other
    // truncated relevant history prevents a complete count or ancestry decision.
    let fork_ancestors =
        reader.call::<BTreeSet<String>>(json!({"op":"ancestors","commit":fork}))?;
    let boundaries: Vec<String> = reader.call(json!({"op":"shallow-boundaries"}))?;
    for s in &boundaries {
        if verified_branch::truncates_branch_history(
            dev_ancestors.contains(s),
            branch_ancestors.contains(s),
            fork_ancestors.contains(s),
        ) {
            return Err("E_HISTORY_MISSING: truncated ancestry beyond fork".into());
        }
    }
    if !verified_branch::fork_is_common(
        dev_ancestors.contains(fork),
        branch_ancestors.contains(fork),
    ) {
        return Err("E_BRANCH_CONTEXT: fork is not a common ancestor".into());
    }
    let behind = dev_ancestors.difference(&fork_ancestors).count();
    let count = w["staleness"]["max_behind_commits"]
        .as_f64()
        .filter(|v| v.is_finite() && *v >= 0.0)
        .ok_or("E_BRANCH_CONTEXT: invalid count threshold")?;
    // The JSON/floating-point threshold is an external input adapter. Once
    // validated and normalized, the admission decision is owned by Verus.
    let max_behind = count as usize;
    if !verified_branch::admitted_freshness(
        landed,
        verified_branch::commit_count_within_limit(behind, max_behind),
    ) {
        return Err(format!(
            "E_BRANCH_STALE: behind={behind}; age_ns={}",
            age.whole_nanoseconds()
        ));
    }
    let mut state = json!({"kind":kind_name,"branch_ref":source,"fork_point":fork,"behind_commits":behind,"age_seconds":age.as_seconds_f64(),"branch_started_at":ctx["branch_started_at"],"observed_at":ctx["observed_at"]});
    if landed {
        state["admission"] = json!("accepted-landed-source");
    }
    Ok(state)
}
