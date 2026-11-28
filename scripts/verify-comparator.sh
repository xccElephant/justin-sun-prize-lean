#!/usr/bin/env bash
set -euo pipefail

repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

lake exe cache get

configs=("$@")
if [ "${#configs[@]}" -eq 0 ]; then
  configs=(
    "FCPalomar/Erdos162/comparator.json"
    "FCPalomar/Erdos1087/comparator.json"
  )
fi

for cfg_src in "${configs[@]}"; do
  echo "=== Running lake comparator for $cfg_src ==="
  config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
  python3 - "$cfg_src" "$config" "$prefix" <<'PYEOF'
import json, pathlib, sys
source, destination, prefix = sys.argv[1:]
config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
if not isinstance(config, dict):
    raise SystemExit(f"error: {source} must contain one JSON object")
if "external_kernels" in config:
    raise SystemExit(f"error: {source}: external_kernels is not a submitter field")
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PYEOF
  lake comparator --config "$config"
  rm -f "$config"
done
