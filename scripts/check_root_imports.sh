#!/usr/bin/env bash
# Verify that every .lean file is imported by the root file: `scripts/check_root_imports.sh`.
# `FormalSchemes.lean` has no header, so `mk_all --check` applies to it directly.
set -euo pipefail
cd "$(dirname "$0")/.."
exec lake exe mk_all --lib FormalSchemes --git --check
