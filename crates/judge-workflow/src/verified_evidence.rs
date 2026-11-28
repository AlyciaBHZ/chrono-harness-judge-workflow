//! Workflow evidence admission is a proved conjunction over adapted facts.
#![allow(unexpected_cfgs)]

use vstd::contrib::exec_spec::ExecSpecEq;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "installed_judge.rs"]
pub mod installed;
#[cfg(verus_keep_ghost)]
#[path = "wire.rs"]
pub mod wire;

#[cfg(verus_keep_ghost)]
#[path = "evidence.rs"]
pub mod evidence;

#[cfg(verus_keep_ghost)]
#[path = "facts.rs"]
pub mod facts;
#[cfg(verus_keep_ghost)]
#[path = "projects.rs"]
pub mod projects;
#[cfg(verus_keep_ghost)]
#[path = "query.rs"]
pub mod query;
#[cfg(verus_keep_ghost)]
#[path = "registration.rs"]
pub mod registration;
#[cfg(verus_keep_ghost)]
#[path = "routes.rs"]
pub mod routes;
#[cfg(verus_keep_ghost)]
#[path = "session.rs"]
pub mod session;

verus! {

pub fn admit_impact(schema: Option<&str>, delta_matches: bool, selection: Option<&str>)
    -> (admitted: bool)
    ensures admitted == (schema.is_some() && schema.unwrap()@ == "chrono-filemap-impact/v6"@
        && delta_matches && selection.is_some()
        && selection.unwrap()@ == "chrono-workflow-selection/v1"@),
{
    match (schema, selection) {
        (Some(schema), Some(selection)) => <&str>::exec_eq(schema, "chrono-filemap-impact/v6")
            && delta_matches && <&str>::exec_eq(selection, "chrono-workflow-selection/v1"),
        _ => false,
    }
}

pub fn admit_method(tool: &str, registered: &str, argv_matches: bool) -> (admitted: bool)
    ensures admitted == (tool@ == registered@ && argv_matches),
{
    <&str>::exec_eq(tool, registered) && argv_matches
}

pub fn admit_plan_binding(binding_matches: bool, root_matches: bool) -> (admitted: bool)
    ensures admitted == (binding_matches && root_matches),
{
    binding_matches && root_matches
}

/// The JSON/process adapters may observe these facts, but this conjunction is
/// the sole owner of the evidence admission decision.
pub open spec fn record_admissible(
    state_executed: bool,
    judge_identity: bool,
    request_identity: bool,
    request_digest: bool,
    successful_exit: bool,
    protocol_status: bool,
    response_bytes: bool,
) -> bool {
    state_executed
        && judge_identity
        && request_identity
        && request_digest
        && successful_exit
        && protocol_status
        && response_bytes
}

/// Combine adapted response/process observations into the proved admission
/// result consumed by the workflow producer.
pub fn admit_record(
    state_executed: bool,
    judge_identity: bool,
    request_identity: bool,
    request_digest: bool,
    successful_exit: bool,
    protocol_status: bool,
    response_bytes: bool,
) -> (admitted: bool)
    ensures admitted == record_admissible(
        state_executed,
        judge_identity,
        request_identity,
        request_digest,
        successful_exit,
        protocol_status,
        response_bytes,
    ),
{
    state_executed
        && judge_identity
        && request_identity
        && request_digest
        && successful_exit
        && protocol_status
        && response_bytes
}


#[derive(PartialEq, Eq)]
pub enum GitFactBindingError {
    LocalProcesses,
    RegistrationProcesses,
    DifferentBinding,
}

/// Bind the two observation headers before accepting any registration processes.
pub fn registration_processes<T>(
    local_count: Option<usize>,
    registration: Option<T>,
    headers_match: bool,
) -> (result: Result<(usize, T), GitFactBindingError>)
    ensures result == match (local_count, registration) {
        (None, _) => Err(GitFactBindingError::LocalProcesses),
        (Some(_), None) => Err(GitFactBindingError::RegistrationProcesses),
        (Some(position), Some(records)) => if headers_match {
            Ok((position, records))
        } else {
            Err(GitFactBindingError::DifferentBinding)
        },
    },
{
    match (local_count, registration) {
        (None, _) => Err(GitFactBindingError::LocalProcesses),
        (Some(_), None) => Err(GitFactBindingError::RegistrationProcesses),
        (Some(position), Some(records)) => {
            if headers_match { Ok((position, records)) }
            else { Err(GitFactBindingError::DifferentBinding) }
        }
    }
}

/// Preserve the selected identity on either outcome. The caller reads and
/// hashes only this entry, so a rejected entry cannot fall through to another.
pub fn bind_digest<T>(selected: T, actual: &str, expected: &str) -> (result: Result<T, T>)
    ensures result == if actual@ == expected@ { Ok(selected) } else { Err(selected) },
{
    if <&str>::exec_eq(actual, expected) { Ok(selected) } else { Err(selected) }
}

}
