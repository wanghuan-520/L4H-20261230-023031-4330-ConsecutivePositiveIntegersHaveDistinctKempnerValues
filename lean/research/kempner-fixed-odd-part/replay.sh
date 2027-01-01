#!/bin/sh
set -eu

proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
topic_lean_dir=$(CDPATH= cd -- "$proof_dir/../.." && pwd)
lean_env_dir=${1:-"$topic_lean_dir/environment"}
target="$topic_lean_dir/targets/proposition/Target.lean"
expected_digest=94e64f590ed7f0019a7265dab3f378670a8182c17593bb7fb9b6147caf2c04ec
actual_digest=$(shasum -a 256 "$target" | cut -d ' ' -f 1)
test "$actual_digest" = "$expected_digest"
cd "$lean_env_dir"
lean_path=$(lake env printenv LEAN_PATH)
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir:$lean_path"
lean --version
lean -j1 --root="$(dirname "$target")" --trust=0 -DwarningAsError=true \
  -o "$build_dir/Target.olean" "$target"
lean -j1 --root="$proof_dir" --trust=0 -DwarningAsError=true \
  -o "$build_dir/KempnerThreeFive.olean" "$proof_dir/KempnerThreeFive.lean"
leanchecker -v KempnerThreeFive
