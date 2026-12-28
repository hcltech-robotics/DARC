import DARCIV

/-! Extract local dependencies from elaborated types and bodies. The
Python verifier projects these edges onto the public theorem inventory. -/
open Lean

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let originOf (n : Name) : Option Name := do
    let i ← env.getModuleIdxFor? n
    let m ← env.header.moduleNames[i.toNat]?
    guard (#[`DARC,`DARCOptics,`DARCII,`DARCIII,`DARCIV,`DARCIVContinuum].any (·.isPrefixOf m))
    return m
  for (name, info) in env.constants.toList do
    let some origin := originOf name | continue
    let deps := info.getUsedConstantsAsSet.toList.filter (fun n => (originOf n).isSome)
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module",toJson origin.toString),
      ("uses",toJson (deps.map Name.toString))]
    IO.println row.compress
