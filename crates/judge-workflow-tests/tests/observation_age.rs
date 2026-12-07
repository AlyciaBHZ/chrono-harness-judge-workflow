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

#[cfg(not(verus_keep_ghost))]
#[test]
fn published_branch_is_bound_to_the_pull_merge_and_accepted_landing() {
    use chrono_judge_workflow::published_round;
    use sha2::{Digest, Sha256};
    let target = "host/books";
    let publication = json!({"repository":"writer/books", "target_repository":target,
        "source_ref":"feat/ordinary", "target_ref":"main", "first_remote_commit":"first",
        "published_at":"2026-12-02T01:00:00Z", "target_commit":"target-before-birth",
        "target_activity":1,"publication_activity":2});
    let digest = hex::encode(Sha256::digest(serde_json::to_vec(&publication).unwrap()));
    let ctx = json!({"base":"base","candidate":"merge","branch_ref":"feat/ordinary","fork_point":"fork",
        "branch_started_at":"2026-12-02T01:00:00Z","observed_at":"2026-12-02T03:00:00Z",
        "run_kind":"integration","github_branch_publication":publication});
    let origin = json!({"branch_ref":"feat/ordinary","fork_point":"fork","source_head":"first",
        "source_context_sha256":digest,"run_kind":"integration","publication":publication,
        "branch_started_at":"2026-12-02T01:00:00Z"});
    let run = json!({"repository":target,"run_id":42,"run_attempt":2});
    let observation = json!({"origin":origin,"observed_at":ctx["observed_at"]});
    let mut report = json!({"schema":"chrono-ci-inputs/v1","event":"pull_request",
        "source":"pr-workflow-merge-tree","base":"base","candidate":"merge","event_head":"source",
        "initial":false,"full_context":{"semantic_digest":"ctx"},"native_run":run});
    let mut detection = report.clone();
    detection["schema"] = json!("chrono-ci-detection/v2");
    detection
        .as_object_mut()
        .unwrap()
        .extend(run.as_object().unwrap().clone());
    detection["worktree_observation"] = observation;
    report["detection"] = detection;
    let payload = json!({"repository":{"full_name":target},"pull_request":{"number":3,
        "base":{"ref":"main","repo":{"full_name":target}},
        "head":{"ref":"feat/ordinary","repo":{"full_name":"writer/books"},"sha":"source"}}});
    let parents = ["base".to_string(), "source".to_string()];
    assert_eq!(
        published_round(&ctx, "ctx", "main", &report, &payload, &parents),
        Ok(())
    );
    assert!(published_round(&ctx, "ctx", "other", &report, &payload, &parents).is_err());
    assert!(published_round(&ctx, "other", "main", &report, &payload, &parents).is_err());
    assert!(published_round(&ctx, "ctx", "main", &report, &payload, &parents[..1]).is_err());
    assert!(
        published_round(
            &ctx,
            "ctx",
            "main",
            &report,
            &payload,
            &["source".into(), "base".into()]
        )
        .is_err()
    );
    for (path, other) in [
        ("/detection/repository", json!("other/repo")),
        ("/detection/run_attempt", json!(3)),
        ("/detection/run_id", json!(9)),
        ("/detection/candidate", json!("other")),
        (
            "/detection/worktree_observation/origin/source_context_sha256",
            json!("changed"),
        ),
        (
            "/detection/worktree_observation/origin/publication",
            Value::Null,
        ),
        (
            "/detection/worktree_observation/origin/publication/source_ref",
            json!("feat/unrelated"),
        ),
        (
            "/detection/worktree_observation/origin/source_head",
            json!("rebased-source"),
        ),
        (
            "/full_context/semantic_digest",
            json!("changed-effective-input"),
        ),
    ] {
        let mut changed = report.clone();
        *changed.pointer_mut(path).unwrap() = other;
        assert!(
            published_round(&ctx, "ctx", "main", &changed, &payload, &parents).is_err(),
            "{path}"
        );
    }
    for path in [
        "/repository/full_name",
        "/pull_request/base/repo/full_name",
        "/pull_request/head/ref",
        "/pull_request/head/repo/full_name",
        "/pull_request/head/sha",
    ] {
        let mut changed = payload.clone();
        *changed.pointer_mut(path).unwrap() = json!("other");
        assert!(
            published_round(&ctx, "ctx", "main", &report, &changed, &parents).is_err(),
            "{path}"
        );
    }
    for key in ["source", "event", "event_head"] {
        let value = match key {
            "source" => "push-before-after",
            "event" => "push",
            _ => "merge",
        };
        report[key] = json!(value);
        report["detection"][key] = json!(value);
    }
    let pushed = json!({"repository":{"full_name":target},"ref":"refs/heads/main","before":"base",
        "after":"merge","created":false,"deleted":false,"forced":false});
    assert!(published_round(&ctx, "ctx", "main", &report, &pushed, &parents[..1]).is_err());
    report["detection"]["worktree_observation"]["pull_admission"] = json!({"head":"source",
        "target_ref":"main","pull_number":3,"run":41,"attempt":1,
        "range":{"base":"base","candidate":"pr-merge","observed_at":"2026-12-02T02:00:00Z"}});
    assert_eq!(
        published_round(&ctx, "ctx", "main", &report, &pushed, &parents[..1]),
        Ok(())
    );
    assert_eq!(
        published_round(&ctx, "ctx", "main", &report, &pushed, &parents),
        Ok(())
    );
    assert!(
        published_round(
            &ctx,
            "ctx",
            "main",
            &report,
            &pushed,
            &["base".into(), "other".into()]
        )
        .is_err()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn branch_history_queries_compare_all_reachable_commits_on_the_registered_endpoints() {
    use chrono_judge_workflow::history_distance;
    // dev merged two parents after fork, candidate follows the left parent.
    let reachable = |tip: &str| -> Result<&[&str], String> {
        Ok(match tip {
            "old" => &["old"],
            "fork" => &["old", "fork"],
            "left" => &["old", "fork", "left"],
            "candidate" => &["old", "fork", "left", "candidate"],
            "dev" => &["old", "fork", "left", "right", "dev"],
            "other" => &["other"],
            _ => return Err("missing fixed commit".into()),
        })
    };
    let query = |request: Value| {
        assert_eq!(request["op"], "reachable-difference-count");
        let include = reachable(request["include"].as_str().unwrap())?;
        let exclude = reachable(request["exclude"].as_str().unwrap())?;
        Ok(include.iter().filter(|id| !exclude.contains(id)).count())
    };
    let check = |fork, shallow: &[&str], accepted: Option<&str>| {
        let boundaries = shallow.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let admission = accepted.map(|base: &str| json!({"range":{"base":base}}));
        history_distance(
            "dev",
            "candidate",
            fork,
            &boundaries,
            admission.as_ref(),
            false,
            query,
        )
    };
    assert_eq!(check("fork", &[], None), Ok(3));
    assert_eq!(
        check("fork", &["old", "fork", "other"], Some("left")),
        Ok(1)
    );
    assert_eq!(check("fork", &[], Some("fork")), Ok(0));
    assert_eq!(
        check("left", &[], Some("fork")).unwrap_err(),
        "E_BRANCH_CONTEXT: worktree fork is outside the original PR base history"
    );
    assert_eq!(
        check("fork", &[], Some("other")).unwrap_err(),
        "E_BRANCH_CONTEXT: original PR base is outside the landed target history"
    );
    assert_eq!(
        check("other", &[], None).unwrap_err(),
        "E_BRANCH_CONTEXT: fork is not a common ancestor"
    );
    for tip in ["left", "candidate", "dev"] {
        assert_eq!(
            check("fork", &[tip], None).unwrap_err(),
            "E_HISTORY_MISSING: truncated ancestry beyond fork"
        );
    }
    assert_eq!(
        check("fork", &["missing"], None).unwrap_err(),
        "missing fixed commit"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn published_candidate_freshness_uses_its_checked_base_without_rewriting_origin() {
    use chrono_judge_workflow::history_distance;
    // The first publication remains reachable. Unrelated target commits are
    // already included in this authenticated PR merge candidate.
    let reachable = |tip: &str| -> Result<&[&str], String> {
        Ok(match tip {
            "fork" => &["fork"],
            "base" => &["fork", "a", "b", "c", "d", "base"],
            "merge" => &[
                "fork", "first", "source", "a", "b", "c", "d", "base", "merge",
            ],
            "source" => &["fork", "first", "source"],
            "rebased" => &["rebased"],
            _ => return Err("missing fixed commit".into()),
        })
    };
    let query = |request: Value| {
        assert_eq!(request["op"], "reachable-difference-count");
        let include = reachable(request["include"].as_str().unwrap())?;
        let exclude = reachable(request["exclude"].as_str().unwrap())?;
        Ok(include.iter().filter(|id| !exclude.contains(id)).count())
    };
    let check = |candidate, fork, native, boundaries: &[String]| {
        history_distance("base", candidate, fork, boundaries, None, native, query)
    };
    assert_eq!(check("merge", "fork", true, &[]), Ok(0));
    // The ordinary worktree policy and its existing cap still apply.
    assert_eq!(check("merge", "fork", false, &[]), Ok(5));
    assert_eq!(check("source", "fork", true, &[]), Ok(5));
    assert!(!policy::commit_count_within_limit(5, 3));
    assert_eq!(
        check("rebased", "fork", true, &[]).unwrap_err(),
        "E_BRANCH_CONTEXT: fork is not a common ancestor"
    );
    for native in [false, true] {
        assert_eq!(
            check("merge", "fork", native, &["base".into()]).unwrap_err(),
            "E_HISTORY_MISSING: truncated ancestry beyond fork"
        );
        assert_eq!(
            check("merge", "missing", native, &[]).unwrap_err(),
            "missing fixed commit"
        );
    }
}
