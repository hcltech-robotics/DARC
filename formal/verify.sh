#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source tools/lean-env.sh
lean --version
if [[ "${1:-}" == "--fetch" ]]; then
  lake exe cache get Mathlib.Analysis.Calculus.Deriv.Slope Mathlib.Data.Real.StarOrdered \
    Mathlib.LinearAlgebra.CrossProduct Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
    Mathlib.LinearAlgebra.Matrix.PosDef Mathlib.Probability.Distributions.Gaussian.Basic \
    Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs Mathlib.LinearAlgebra.UnitaryGroup \
    Mathlib.GroupTheory.GroupAction.Basic Mathlib.GroupTheory.GroupAction.Hom \
    Mathlib.Tactic.Abel Mathlib.Tactic.Ring
  shift
fi
if [[ $# -ne 0 ]]; then echo "Usage: bash verify.sh [--fetch]" >&2; exit 2; fi
lake build DARC DARCOptics
for file in DARC.lean DARC/*.lean; do
  lake env lean -DwarningAsError=true "$file"
done
work="$(mktemp -d)"
trap 'rm -f "$work/core" "$work/audit" "$work/index" "$work/api"; rmdir "$work"' EXIT
for item in AuditSymmetry:api Audit:core AuditOptics:audit Index:index; do
  echo "Checking ${item%:*}.lean"
  lake env lean -DwarningAsError=true "${item%:*}.lean" > "$work/${item#*:}" || {
    tail -n 15 "$work/${item#*:}"; exit 1;
  }
done
grep -F "'DARC.Optics.Symmetry.correspondence' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/api"
python3 -B tools/verify_index.py "$work/index" "$work/audit" "$work/core"
python3 -B tools/test_joint.py
python3 -B tools/test_transport.py
python3 -B tools/test_symmetry.py
