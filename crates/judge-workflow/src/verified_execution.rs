//! Workflow execution completion admission is a proved conjunction over facts
//! adapted from the concrete plan and results records.
#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "verified_response.rs"]
pub mod response;

#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub mod commands;
#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
pub mod workflow;

verus! {

pub enum VerdictMode<T> {
    Contribution(T),
    Global(GlobalMode),
}

pub enum GlobalMode {
    Integration,
    Delivery,
    Ordinary,
}

/// A scoped unit contributes only. Global integration takes precedence over
/// the delivery obligation, which applies to explicit delivery runs.
pub fn verdict_mode<T>(
    unit: Option<T>,
    run: bool,
    integration_required: bool,
) -> (mode: VerdictMode<T>)
    ensures mode == match unit {
        Some(unit) => VerdictMode::Contribution(unit),
        None => VerdictMode::Global(if run { GlobalMode::Integration }
                else if integration_required { GlobalMode::Delivery }
                else { GlobalMode::Ordinary }),
    },
{
    match unit {
        Some(unit) => VerdictMode::Contribution(unit),
        None => VerdictMode::Global(if run { GlobalMode::Integration }
                else if integration_required { GlobalMode::Delivery }
                else { GlobalMode::Ordinary }),
    }
}

/// Reject an invalid seal before evaluating any workflow evidence.
pub fn admitted_request<T, E>(request: T, admission: Result<(), E>) -> (result: Result<T, E>)
    ensures result == match admission {
        Ok(()) => Ok(request),
        Err(error) => Err(error),
    },
{
    match admission {
        Ok(()) => Ok(request),
        Err(error) => Err(error),
    }
}

pub fn admit_contribution(scope_matches: bool, has_completion: bool) -> (admitted: bool)
    ensures admitted == (scope_matches && !has_completion),
{
    scope_matches && !has_completion
}

/// The route query must name the plan and account for every operation.
pub fn admit_receipt_reply(
    plan_matches: bool, returned: usize, planned: usize, all_present: bool,
) -> (admitted: bool)
    ensures admitted == (plan_matches && returned == planned && all_present),
{
    plan_matches && returned == planned && all_present
}

pub fn admit_operation(has_error: bool, passed: bool) -> (admitted: bool)
    ensures admitted == (!has_error && passed),
{
    !has_error && passed
}

/// A collected execution is admissible only when every identity and shape
/// fact checked by the Rust adapter is present.
pub open spec fn collected_admissible(
    completion_schema: bool,
    completion_status: bool,
    collection_scope: bool,
    selected_identity: bool,
    no_executed_records: bool,
    no_blocked_records: bool,
    plan_identity: bool,
    result_selected_identity: bool,
    test_statuses: bool,
) -> bool {
    completion_schema
        && completion_status
        && collection_scope
        && selected_identity
        && no_executed_records
        && no_blocked_records
        && plan_identity
        && result_selected_identity
        && test_statuses
}

/// The adapter supplies the concrete comparisons; this function owns the
/// collected completion decision consumed by the workflow producer.
pub fn admit_collected(
    completion_schema: bool,
    completion_status: bool,
    collection_scope: bool,
    selected_identity: bool,
    no_executed_records: bool,
    no_blocked_records: bool,
    plan_identity: bool,
    result_selected_identity: bool,
    test_statuses: bool,
) -> (admitted: bool)
    ensures admitted == collected_admissible(
        completion_schema,
        completion_status,
        collection_scope,
        selected_identity,
        no_executed_records,
        no_blocked_records,
        plan_identity,
        result_selected_identity,
        test_statuses,
    ),
{
    completion_schema
        && completion_status
        && collection_scope
        && selected_identity
        && no_executed_records
        && no_blocked_records
        && plan_identity
        && result_selected_identity
        && test_statuses
}

pub fn admit_unit_coverage(
    required: usize,
    distinct_required: usize,
    reports: usize,
    unique_reports: bool,
    matched_required: usize,
) -> (admitted: bool)
    ensures admitted == (required == distinct_required && unique_reports
        && reports >= distinct_required && matched_required == distinct_required),
{
    required == distinct_required && unique_reports
        && reports >= distinct_required && matched_required == distinct_required
}

/// A non-collected execution is admissible only when its plan, scope,
/// selected tests, statuses and operation count agree with the plan.
pub open spec fn execution_admissible(
    plan_identity: bool,
    scope_allowed: bool,
    selected_identity: bool,
    test_identity: bool,
    all_passed: bool,
    operation_count: bool,
) -> bool {
    plan_identity
        && scope_allowed
        && selected_identity
        && test_identity
        && all_passed
        && operation_count
}

/// Consume adapted execution facts through the proved ordinary-execution
/// decision. Per-operation receipt and process checks remain in their owners.
pub fn admit_execution(
    plan_identity: bool,
    scope_allowed: bool,
    selected_identity: bool,
    test_identity: bool,
    all_passed: bool,
    operation_count: bool,
) -> (admitted: bool)
    ensures admitted == execution_admissible(
        plan_identity,
        scope_allowed,
        selected_identity,
        test_identity,
        all_passed,
        operation_count,
    ),
{
    plan_identity
        && scope_allowed
        && selected_identity
        && test_identity
        && all_passed
        && operation_count
}

}
