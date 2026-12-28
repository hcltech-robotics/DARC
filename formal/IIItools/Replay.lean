import Lean.Replay

/-!
Recheck the compiled local declarations with the Lean kernel. The receiving
environment imports only the external dependencies. No local constant may
already be present. Reject all declarations that the replay utility would
skip and check that every requested declaration appears in the result.
-/

open Lean

def external : Array Import :=
  #[`Mathlib.Analysis.Calculus.Deriv.Slope,
    `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic,
    `Mathlib.Data.Real.StarOrdered,
    `Mathlib.GroupTheory.GroupAction.Basic,
    `Mathlib.GroupTheory.GroupAction.Hom,
    `Mathlib.LinearAlgebra.CrossProduct,
    `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs,
    `Mathlib.LinearAlgebra.Matrix.NonsingularInverse,
    `Mathlib.LinearAlgebra.Matrix.PosDef,
    `Mathlib.LinearAlgebra.UnitaryGroup,
    `Mathlib.Probability.Distributions.Gaussian.Basic,
    `Mathlib.Tactic.Abel, `Mathlib.Tactic.Ring].map fun n => {module := n}

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let compiled ← importModules #[{module := `DARCIV}] {}
  let base ← importModules external {}
  let mut inputs : Std.HashMap Name ConstantInfo := {}
  let mut second := 0
  let mut third := 0
  let mut fourth := 0
  for (name, info) in compiled.constants.toList do
    let some i := compiled.getModuleIdxFor? name | continue
    let origin := compiled.header.moduleNames[i.toNat]!
    let partII := (`DARCII).isPrefixOf origin
    let partIII := (`DARCIII).isPrefixOf origin
    let partIV := (`DARCIV).isPrefixOf origin || (`DARCIVContinuum).isPrefixOf origin
    unless partIV || partIII || partII || (`DARC).isPrefixOf origin || (`DARCOptics).isPrefixOf origin do continue
    if base.contains name then throw <| IO.userError s!"Already imported: {name}"
    if info.isPartial || info.isUnsafe then throw <| IO.userError s!"Would skip: {name}"
    if let .axiomInfo _ := info then throw <| IO.userError s!"Local axiom: {name}"
    if partII then second := second + 1
    if partIII then third := third + 1
    if partIV then fourth := fourth + 1
    inputs := inputs.insert name info
  if inputs.size != 3543 || second != 530 || third != 496 || fourth != 1244 then
    throw <| IO.userError s!"Unexpected input counts: {inputs.size}, {second}, {third}, {fourth}"
  let checked ← base.replay inputs
  for (name, info) in inputs.toList do
    let some actual := checked.find? name | throw <| IO.userError s!"Absent: {name}"
    unless actual.type == info.type do throw <| IO.userError s!"Type mismatch: {name}"
  IO.println s!"Lean kernel replay passed for {inputs.size} local declarations, including {second} in DARC II, {third} in DARC III and {fourth} in DARC IV."
