//! Independent expectations also checked by the ordinary Rust test executable.
#![allow(unexpected_cfgs)]

#[path = "../../judge-workflow/src/verified_transition.rs"]
mod policy;

use policy::{ConversionFacts, MigrationError, MigrationFacts, RetirementError};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {

#[cfg(verus_keep_ghost)]
fn only_an_actual_version_transition_is_returned_with_both_values() {
    let same = policy::transition::schema_change(7, 7);
    let forward = policy::transition::schema_change(2, 4);
    let backward = policy::transition::schema_change(4, 2);
    assert(same.is_none() && forward == Some((2u64,4u64)) && backward == Some((4u64,2u64)));
}


#[cfg(verus_keep_ghost)]
fn required_declaration_priority(has_declaration: bool, request_error: bool, has_obligations: bool, message: &str) {
    let c = 11u8; let q = 22u8; let rows = 33u8;
    let requests = if request_error { Err(message) } else { Ok(&q) };
    let declaration = if has_declaration { Some((&c, requests)) } else { None };
    let obligations = if has_obligations { Some(&rows) } else { None };
    let result = policy::transition_inputs(declaration, obligations);
    if !has_declaration { assert(result.unwrap_err()@ == "missing workflow transition declarations"@); }
    else if request_error { assert(result.unwrap_err()@ == message@); }
    else if !has_obligations { assert(result.unwrap_err()@ == "E_RETIREMENT: missing obligations"@); }
    else { assert(result.unwrap() == (&c,&q,&rows)); }
}

#[cfg(verus_keep_ghost)]
fn required_repair_identity(node: &str, other: &str) {
    let missing = policy::repair_node(None);
    assert(missing.unwrap_err()@ == "E_RETIREMENT: test node"@);
    let original = policy::repair_node(Some(node));
    assert(original.unwrap()@ == node@);
    let absent = policy::repair_target(node, None);
    let unassigned = policy::repair_target(node, Some(None));
    let assigned = policy::repair_target(node, Some(Some(other)));
    assert(absent@ == node@ && unassigned@ == node@ && assigned@ == other@);
}


fn expect(out: Result<(), MigrationError>, expected: Option<MigrationError>)
    requires match expected {
        None => out.is_ok(),
        Some(error) => out == Err::<(), MigrationError>(error),
    },
{
    match (out, expected) {
        (Ok(()), None) => {},
        (Err(actual), Some(expected)) => match (actual, expected) {
            (MigrationError::DeclarationCount, MigrationError::DeclarationCount) => {},
            (MigrationError::UnexpectedConversion, MigrationError::UnexpectedConversion) => {},
            (MigrationError::MissingExecution, MigrationError::MissingExecution) => {},
            (MigrationError::PairMismatch, MigrationError::PairMismatch) => {},
            (MigrationError::ConversionMismatch, MigrationError::ConversionMismatch) => {},
            _ => { panic!(); },
        },
        _ => { panic!(); },
    }
}

fn good_conversion() -> (facts: ConversionFacts)
    ensures policy::conversion_admissible(facts),
{
    ConversionFacts {
        process_succeeded: true,
        declared_input_digest_matches: true,
        actual_input_digest_matches: Some(true),
        output_digest_matches: true,
        decoded_output_matches: Some(true),
        mappings_match: true,
    }
}

fn good_migration() -> (facts: MigrationFacts)
    ensures
        facts.declaration_count == 1,
        facts.has_script,
        facts.conversion_present,
        facts.replacement_test_passed,
        facts.script_matches,
        facts.test_matches,
        match facts.conversion {
            Some(conversion) => policy::conversion_admissible(conversion),
            None => false,
        },
{
    MigrationFacts {
        declaration_count: 1,
        has_script: true,
        conversion_present: true,
        replacement_test_passed: true,
        script_matches: true,
        test_matches: true,
        conversion: Some(good_conversion()),
    }
}

fn expect_evidence_error(conversion: Option<ConversionFacts>)
    requires !(match conversion {
        Some(facts) => policy::conversion_admissible(facts),
        None => false,
    }),
{
    let mut facts = good_migration();
    facts.conversion = conversion;
    expect(policy::admit_migration(facts), Some(MigrationError::ConversionMismatch));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn no_script_requires_no_actual_conversion() {
    let facts = MigrationFacts {
        declaration_count: 1,
        has_script: false,
        conversion_present: false,
        replacement_test_passed: false,
        script_matches: false,
        test_matches: false,
        conversion: None,
    };
    expect(policy::admit_migration(facts), None);
    let mut facts = good_migration();
    facts.has_script = false;
    expect(policy::admit_migration(facts), Some(MigrationError::UnexpectedConversion));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn exactly_one_declaration_is_required() {
    expect(policy::admit_declaration(1), None);
    expect(policy::admit_declaration(0), Some(MigrationError::DeclarationCount));
    expect(policy::admit_declaration(2), Some(MigrationError::DeclarationCount));
    expect(policy::admit_declaration(usize::MAX), Some(MigrationError::DeclarationCount));
    let mut facts = good_migration();
    facts.declaration_count = 0;
    expect(policy::admit_migration(facts), Some(MigrationError::DeclarationCount));
    let mut facts = good_migration();
    facts.declaration_count = 2;
    expect(policy::admit_migration(facts), Some(MigrationError::DeclarationCount));
    let mut facts = good_migration();
    facts.declaration_count = usize::MAX;
    expect(policy::admit_migration(facts), Some(MigrationError::DeclarationCount));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn every_scripted_fact_is_required() {
    expect(policy::admit_migration(good_migration()), None);
    let mut facts = good_migration();
    facts.replacement_test_passed = false;
    expect(policy::admit_migration(facts), Some(MigrationError::MissingExecution));
    let mut facts = good_migration();
    facts.conversion_present = false;
    expect(policy::admit_migration(facts), Some(MigrationError::MissingExecution));
    let mut facts = good_migration();
    facts.script_matches = false;
    expect(policy::admit_migration(facts), Some(MigrationError::PairMismatch));
    let mut facts = good_migration();
    facts.test_matches = false;
    expect(policy::admit_migration(facts), Some(MigrationError::PairMismatch));
    expect_evidence_error(None);
    let mut conversion = good_conversion();
    conversion.process_succeeded = false;
    expect_evidence_error(Some(conversion));
    let mut conversion = good_conversion();
    conversion.declared_input_digest_matches = false;
    expect_evidence_error(Some(conversion));
    let mut conversion = good_conversion();
    conversion.actual_input_digest_matches = Some(false);
    expect_evidence_error(Some(conversion));
    let mut conversion = good_conversion();
    conversion.actual_input_digest_matches = None;
    expect_evidence_error(Some(conversion));
    let mut conversion = good_conversion();
    conversion.output_digest_matches = false;
    expect_evidence_error(Some(conversion));
    let mut conversion = good_conversion();
    conversion.decoded_output_matches = Some(false);
    expect_evidence_error(Some(conversion));
    let mut conversion = good_conversion();
    conversion.decoded_output_matches = None;
    expect_evidence_error(Some(conversion));
    let mut conversion = good_conversion();
    conversion.mappings_match = false;
    expect_evidence_error(Some(conversion));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn all_invalid_facts_are_rejected() {
    let facts = MigrationFacts {
        declaration_count: 0,
        has_script: true,
        conversion_present: false,
        replacement_test_passed: false,
        script_matches: false,
        test_matches: false,
        conversion: None,
    };
    expect(policy::admit_migration(facts), Some(MigrationError::DeclarationCount));
    let mut facts = good_migration();
    facts.replacement_test_passed = false;
    facts.script_matches = false;
    facts.conversion = None;
    expect(policy::admit_migration(facts), Some(MigrationError::MissingExecution));
    let mut facts = good_migration();
    facts.test_matches = false;
    facts.conversion = None;
    expect(policy::admit_migration(facts), Some(MigrationError::PairMismatch));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retirement_keeps_the_requested_identity_and_first_failure() {
    use RetirementError::*;
    proof { reveal_strlit("passed"); reveal_strlit("failed");
        assert("passed"@[0] == 'p' && "failed"@[0] == 'f'); reveal_strlit("test:new"); reveal_strlit("test:other");
        assert("test:new"@.len() != "test:other"@.len()); }
    let request = Some("test:new");
    let passed = Some("passed");
    let ok = policy::retirement_status(request, passed, true, Some(request), true);
    match ok {
        Ok(status) => if status != "replaced" { panic!(); },
        _ => { panic!(); },
    }
    let ok = policy::retirement_status(None, None, true, Some(None), true);
    match ok {
        Ok(status) => if status != "retired" { panic!(); },
        _ => { panic!(); },
    }
    if !policy::retirement_status(request, passed, false, None, true).is_ok() { panic!(); }
    if !matches!(policy::retirement_status(request, Some("failed"), true, None, false),
                 Err(ReplacementNotExecuted)) { panic!(); }
    if !matches!(policy::retirement_status(request, passed, true, Some(Some("test:other")), false),
                 Err(MissingObligation)) { panic!(); }
    if !matches!(policy::retirement_status(None, None, true, None, true),
                 Err(MissingObligation)) { panic!(); }
    if !matches!(policy::retirement_status(None, None, true, Some(None), false),
                 Err(MissingOldCost)) { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn repaired_ambiguity_needs_the_passing_replacement_and_old_cost() {
    proof { reveal_strlit("passed"); reveal_strlit("failed");
        assert("passed"@[0] == 'p' && "failed"@[0] == 'f'); }
    if !policy::repair_is_complete(true, Some("passed"), true) { panic!(); }
    if policy::repair_is_complete(false, Some("passed"), true) { panic!(); }
    if policy::repair_is_complete(true, None, true) { panic!(); }
    if policy::repair_is_complete(true, Some("failed"), true) { panic!(); }
    if policy::repair_is_complete(true, Some("passed"), false) { panic!(); }
}

}
