#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../../judge-workflow/src/verified_branch.rs"]
mod policy;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn admission_observation_is_between_birth_and_landing() {
    if !policy::ordered_admission(1,1,3) || !policy::ordered_admission(1,3,3) { panic!(); }
    if policy::ordered_admission(1,0,3) || policy::ordered_admission(1,4,3) { panic!(); }
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_judge_workflow::check_observation_age;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};

#[cfg(not(verus_keep_ghost))]
fn check(observed: &str, hours: Value) -> Result<(), (u8, String)> {
    let request = json!({
        "context": {
            "branch_started_at": "2026-01-01T00:00:00Z",
            "observed_at": observed,
        },
        "workflow": {"staleness": {"max_age_hours": hours}},
    });
    check_observation_age(serde_json::to_vec(&request).unwrap().as_slice())
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn accepts_exact_boundary_and_reports_the_original_stale_age() {
    assert_eq!(check("2026-01-01T00:30:00Z", json!(0.5)), Ok(()));
    assert_eq!(
        check("2026-01-01T00:30:00.000000001Z", json!(0.5)),
        Err((1, "E_BRANCH_STALE: age_ns=1800000000001".into()))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn distinguishes_invalid_context_from_staleness() {
    for (time, hours, message) in [
        ("2025-12-31T23:59:59Z", json!(1), "negative age"),
        ("2026-01-01T01:00:00+01:00", json!(1), "time must be UTC"),
        ("2026-01-01T00:00:00Z", json!(-1), "invalid age threshold"),
    ] {
        assert_eq!(
            check(time, hours),
            Err((2, format!("E_BRANCH_CONTEXT: {message}")))
        );
    }
    assert_eq!(
        check_observation_age(b"{}".as_slice()),
        Err((2, "E_BRANCH_CONTEXT: missing observed_at".into()))
    );
    let (code, message) = check_observation_age(b"[] trailing".as_slice()).unwrap_err();
    assert_eq!(code, 2);
    assert!(message.starts_with("E_BRANCH_CONTEXT: invalid observation request:"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn landed_push_binds_the_accepted_origin_and_native_target() {
    use chrono_judge_workflow::landed_admission;
    let ctx = json!({
        "base":"before","candidate":"after","branch_ref":"integration/companion",
        "fork_point":"fork","branch_started_at":"2026-12-02T01:00:00Z","run_kind":"integration","observed_at":"2026-12-02T03:00:00Z"
    });
    let payload = json!({"ref":"refs/heads/dev","before":"before","after":"after","created":false,"deleted":false,"forced":false});
    let origin = json!({"branch_ref":"integration/companion","fork_point":"fork","source_head":"source","branch_started_at":"2026-12-02T01:00:00Z","run_kind":"integration","source_context_sha256":"1".repeat(64)});
    let admission = json!({"range":{"base":"original-base","candidate":"original-merge","observed_at":"2026-12-02T02:00:00Z"},"head":"source","target_ref":"dev","pull_number":17,"run":89,"attempt":2});
    let observation =
        json!({"origin":origin,"pull_admission":admission,"observed_at":"2026-12-02T03:00:00Z"});
    let report = json!({
        "schema":"chrono-ci-inputs/v1","source":"push-before-after","event":"push","base":"before","candidate":"after",
        "event_head":"after","initial":false,"full_context":{"semantic_digest":"context"},
        "detection":{"event":"push","source":"push-before-after","base":"before","candidate":"after","event_head":"after","worktree_observation":observation}
    });
    assert_eq!(
        landed_admission(&ctx, "context", "dev", &report, &payload),
        Ok(Some(admission))
    );
    let mut unregistered = report.clone();
    unregistered["detection"]["worktree_observation"] = Value::Null;
    assert_eq!(
        landed_admission(&ctx, "context", "dev", &unregistered, &payload),
        Ok(None)
    );
    for (pointer, replacement) in [
        ("/detection/base", json!("other")),
        (
            "/detection/worktree_observation/pull_admission/range/observed_at",
            json!("2026-12-02T04:00:00Z"),
        ),
        (
            "/detection/worktree_observation/pull_admission/attempt",
            json!(0),
        ),
        ("/full_context/semantic_digest", json!("changed")),
        (
            "/detection/worktree_observation/origin/fork_point",
            json!("elsewhere"),
        ),
        (
            "/detection/worktree_observation/observed_at",
            json!("changed"),
        ),
        (
            "/detection/worktree_observation/pull_admission/head",
            Value::Null,
        ),
    ] {
        let mut changed = report.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        assert!(
            landed_admission(&ctx, "context", "dev", &changed, &payload).is_err(),
            "{pointer}"
        );
    }
    for (key, replacement) in [
        ("ref", json!("refs/heads/feature/a")),
        ("after", json!("other")),
        ("forced", json!(true)),
    ] {
        let mut changed = payload.clone();
        changed[key] = replacement;
        assert!(
            landed_admission(&ctx, "context", "dev", &report, &changed).is_err(),
            "{key}"
        );
    }
}
