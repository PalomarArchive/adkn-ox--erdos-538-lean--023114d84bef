#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

lake --wfail build Solution
for file in Audit/Results.lean Audit/Base.lean Audit/Extension.lean; do
  lake env lean -DwarningAsError=true "$file"
  printf 'Passed %s\n' "$file"
done
