# Source from the project root.
if [[ -x "$PWD/lean-4.24.0-linux_aarch64/bin/lean" && $(uname -m) == aarch64 ]]; then
  export PATH="$PWD/lean-4.24.0-linux_aarch64/bin:$PATH"
  export XDG_CACHE_HOME="$PWD/.cache" MATHLIB_CACHE_DIR="$PWD/.cache/mathlib"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  echo "Install the toolchain specified by lean-toolchain and put lake and lean on PATH." >&2
  exit 1
fi
if [[ "$(lean --version)" != "Lean (version 4.24.0,"* ]]; then
  echo "Expected Lean 4.24.0 from lean-toolchain" >&2
  exit 1
fi
