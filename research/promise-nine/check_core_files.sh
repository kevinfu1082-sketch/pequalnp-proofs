#!/usr/bin/env bash
# Called inside `lake env` from the pinned project's lean/ directory.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$root${LEAN_PATH:+:$LEAN_PATH}"
for mod in "$@"; do
  lean -M 6700 -s 256000 -R "$root" -o "$root/$mod.olean" "$root/$mod.lean"
done
