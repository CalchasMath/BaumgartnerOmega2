#!/bin/sh
# Optional additional replay in an empty kernel environment, including imports.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

lake --wfail build
lake env leanchecker --fresh --verbose Baumgartner
printf '%s\n' 'Fresh kernel replay passed.'
