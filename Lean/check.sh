#!/bin/sh
# Run from any directory. The manifest fixes the dependency revisions.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"

lake env lean --version
lake --wfail build
lake env lean -DwarningAsError=true Review.lean
lake env lean -DwarningAsError=true CheckAxioms.lean
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose Baumgartner BAOmega2 NoAronszajn
printf '%s\n' 'Build, statement checks, axiom audit and kernel replay passed.'
