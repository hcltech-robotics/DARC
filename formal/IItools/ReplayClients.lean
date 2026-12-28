import Lean.Replay

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mods : Array Name := #[`IItools.Calibration, `IItools.Sampling]
  let env ← importModules (mods.map fun m => {module := m}) {}
  let basis ← importModules #[{module := `DARCII}] {}
  let mut own : Std.HashMap Name ConstantInfo := {}
  for (n, v) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless mods.contains env.header.moduleNames[idx.toNat]! do continue
    if basis.contains n || v.isPartial || v.isUnsafe then
      throw <| IO.userError s!"Unchecked or duplicate declaration {n}"
    if let .axiomInfo _ := v then throw <| IO.userError s!"Local postulate {n}"
    own := own.insert n v
  if own.size == 0 then throw <| IO.userError "No supplementary declarations loaded"
  let checked ← basis.replay own
  for (n, info) in own.toList do
    let some actual := checked.find? n | throw <| IO.userError s!"Missing {n}"
    unless actual.type == info.type do throw <| IO.userError s!"Type mismatch for {n}"
  for n in #[`DARC.Optics.Signed.CalibrationChecks.swap_unique,
             `DARC.Optics.Signed.CalibrationChecks.reject_both,
             `DARC.Optics.Signed.SamplingChecks.from_eight,
             `DARC.Optics.Signed.SamplingChecks.same_fibre,
             `DARC.Optics.Signed.SamplingChecks.signed_eight,
             `DARC.Optics.Signed.SamplingChecks.seventh_alias] do
    unless own.contains n do throw <| IO.userError s!"Missing required theorem {n}"
  IO.println s!"Replayed {own.size} supplementary declarations over the unchanged DARCII library."
