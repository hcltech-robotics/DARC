#!/usr/bin/env bash
# DARC I–IV verification. The directory containing this script is the release root.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )) || { (( $# == 1 )) && [[ "$1" != "--fetch" ]]; }; then
  echo "Usage: bash verify.sh [--fetch]" >&2
  exit 2
fi
export PYTHONDONTWRITEBYTECODE=1
# A partial extraction must fail before loading the toolchain or using the network.
for manifest in SHA256SUMS formal/SHA256SUMS; do
  if [[ ! -f "$manifest" || ! -s "$manifest" ]]; then
    echo "Required release manifest missing or empty: $manifest" >&2
    exit 1
  fi
done
sha256sum --strict --quiet --check SHA256SUMS
echo "Release checksums verified."
cd formal
sha256sum --strict --quiet --check SHA256SUMS
echo "Formal source checksums verified."
source tools/lean-env.sh
python3 -B IIItools/package.py
python3 -B IItools/test_release.py
echo "DARC I regression suite"
bash verify.sh "$@"
python3 -B IIItools/package.py --deps
echo "DARC II build and standalone elaboration"
lake build DARCII
for f in DARCII.lean DARCII/*.lean IItools/Consumer.lean; do
  echo "Checking $f"
  lake env lean -DwarningAsError=true "$f"
done
work="$(mktemp -d)"
cleanup() {
  rm -f "$work"/{audit,index,inputs,graph} "$work/IItools/"{Calibration,Sampling}.olean
  rmdir "$work/IItools" "$work"
}
mkdir "$work/IItools"
trap cleanup EXIT
echo "DARC II external calibration and sampling checks"
for f in Calibration Sampling; do
  lake env lean -DwarningAsError=true -o "$work/IItools/$f.olean" "IItools/$f.lean" | tee -a "$work/inputs"
done
cmp "$work/inputs" ../verification/inputs.txt
echo "DARC II transitive axiom audit"
lake env lean -DwarningAsError=true IItools/Audit.lean > "$work/audit" || {
  tail -n 20 "$work/audit"; exit 1;
}
grep -E '^(AXIOMS|CHECKED)|depends on axioms' "$work/audit"
cmp "$work/audit" ../verification/axioms.txt
lake env lean -DwarningAsError=true IItools/Index.lean > "$work/index" || {
  tail -n 10 "$work/index"; exit 1;
}
python3 -B IItools/check.py "$work/index" "$work/audit"
echo "Replaying the independent calibration and sampling clients"
LEAN_PATH="$work:${LEAN_PATH:-}" lake env lean -DwarningAsError=true --run IItools/ReplayClients.lean
python3 -B IItools/checked_joint.py
python3 -B IItools/test_reconstruction.py

echo "DARC III build and standalone elaboration"
lake build DARCIII
for f in DARCIII.lean DARCIII/*.lean IIItools/Consumer.lean; do
  echo "Checking $f"
  lake env lean -DwarningAsError=true "$f"
done
echo "DARC I–III transitive axiom audit"
lake env lean -DwarningAsError=true IIItools/Audit.lean > "$work/audit" || {
  tail -n 20 "$work/audit"; exit 1;
}
grep -E '^(AXIOMS|CHECKED)|depends on axioms' "$work/audit"
cmp "$work/audit" ../verification/axioms-III.txt
lake env lean -DwarningAsError=true IIItools/Index.lean > "$work/index" || {
  tail -n 10 "$work/index"; exit 1;
}
python3 -B IIItools/check.py "$work/index" "$work/audit"

echo "DARC IV camera selection"
if [[ ${1:-} == --fetch ]]; then
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
fi
lake build DARCIV
for f in DARCIV.lean DARCIVContinuum.lean DARCIV/*.lean DARCIVContinuum/*.lean; do
  echo "Checking $f"
  lake env lean -DwarningAsError=true "$f"
done
echo "DARC IV and combined transitive axiom audit"
lake env lean -DwarningAsError=true IVtools/Audit.lean > "$work/audit" || {
  tail -n 20 "$work/audit"; exit 1;
}
grep -E '^(AXIOMS|CHECKED)|depends on axioms' "$work/audit"
cmp "$work/audit" ../verification/axioms-IV.txt
lake env lean -DwarningAsError=true IVtools/Index.lean > "$work/index" || {
  tail -n 10 "$work/index"; exit 1;
}
python3 -B IVtools/check.py "$work/index" "$work/audit"
python3 -B IVtools/test_views.py

echo "Combined dependency graph"
lake env lean -DwarningAsError=true IIItools/Dependencies.lean > "$work/graph" || {
  tail -n 10 "$work/graph"; exit 1;
}
python3 -B IIItools/graph.py "$work/graph"
echo "Replaying DARC I, II, III and IV in a fresh external-only Lean environment"
lake env lean -DwarningAsError=true --run IIItools/Replay.lean
cd ..
sha256sum --strict --quiet --check SHA256SUMS
echo "DARC I–IV verification passed."
