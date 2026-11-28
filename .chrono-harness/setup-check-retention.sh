#!/bin/sh
set -eu
exec chrono-host-bootstrap native-scratch run /bin/sh -ec '
    exec cargo run --quiet --locked --manifest-path crates/judge-workflow/Cargo.toml \
        --target-dir "$CHRONO_NATIVE_SCRATCH/cargo" --example setup_retention
'
