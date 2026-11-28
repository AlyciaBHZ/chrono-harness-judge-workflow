//! Initialize the host's editable retention policy from its registered defaults.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
#[derive(PartialEq, Eq)]
pub enum PolicyAction {
    Initialize,
    Preserve,
    Reject,
}

/// None represents an absent path, and Some carries its regular-file status.
pub fn policy_action(regular_file: Option<bool>) -> (action: PolicyAction)
    ensures action == match regular_file {
        None => PolicyAction::Initialize,
        Some(true) => PolicyAction::Preserve,
        Some(false) => PolicyAction::Reject,
    },
{
    match regular_file {
        None => PolicyAction::Initialize,
        Some(true) => PolicyAction::Preserve,
        Some(false) => PolicyAction::Reject,
    }
}

/// A lost publication race succeeds only if a regular policy won the race.
pub fn publication_accepted(linked: bool, competing: Option<PolicyAction>) -> (ok: bool)
    ensures ok == (linked || competing == Some(PolicyAction::Preserve)),
{
    linked || matches!(competing, Some(PolicyAction::Preserve))
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{PolicyAction, policy_action, publication_accepted};
    use std::fs::{self, OpenOptions};
    use std::io::{self, Write};
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::Path;
    use std::time::{SystemTime, UNIX_EPOCH};

    const DEFAULT_POLICY: &[u8] = br#"{
  "schema": "chrono-output-retention/v2",
  "max_lifetime_seconds": 86400,
  "producers": {
    "lifecycle-original": [
      ".chrono-harness/state/worktrees/",
      ".chrono-harness/state/automatic-cleanup-v2/"
    ],
    "lifecycle-state-original": [
      ".chrono-harness/state/automatic-cleanup-v2/"
    ],
    "check-original": [
      ".chrono-harness/state/"
    ]
  },
  "keep_seconds": 86400,
  "diagnostic_keep_seconds": 86400,
  "max_related_outputs": 512,
  "max_summaries": 128,
  "max_nodes_per_round": 256,
  "max_bytes_per_round": 67108864,
  "max_millis_per_round": 25,
  "max_output_bytes": 1073741824,
  "metadata_keep_seconds": 86400,
  "max_manifest_nodes": 16384,
  "max_metadata_bytes_per_round": 67108864
}
"#;

    fn inspect(path: &Path) -> io::Result<PolicyAction> {
        let regular_file = match fs::symlink_metadata(path) {
            Ok(metadata) => Some(metadata.is_file()),
            Err(error) if error.kind() == io::ErrorKind::NotFound => None,
            Err(error) => return Err(error),
        };
        Ok(policy_action(regular_file))
    }

    pub fn initialize(path: &Path) -> Result<(), Box<dyn std::error::Error>> {
        match inspect(path)? {
            PolicyAction::Preserve => return Ok(()),
            PolicyAction::Reject => {
                return Err(format!("expected a regular host policy at {}", path.display()).into());
            }
            PolicyAction::Initialize => {}
        };

        let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let temp = path.with_file_name(format!(".check-retention.{}.{stamp}", std::process::id()));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&temp)?;
        let written = file.write_all(DEFAULT_POLICY);
        drop(file);
        let published = written.and_then(|()| fs::hard_link(&temp, path));
        let cleaned = fs::remove_file(&temp);
        if let Err(error) = published {
            let competing = if error.kind() == io::ErrorKind::AlreadyExists {
                Some(inspect(path)?)
            } else {
                None
            };
            if !publication_accepted(false, competing) {
                return Err(format!("cannot install {}: {error}", path.display()).into());
            }
        }
        cleaned?;
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
fn main() -> std::process::ExitCode {
    match native::initialize(std::path::Path::new(".chrono-harness/retention.json")) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            std::process::ExitCode::FAILURE
        }
    }
}
