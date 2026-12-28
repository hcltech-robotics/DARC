import DARCIV

/-! Export the names, types and source locations from the compiled Part IV libraries. -/
open Lean

run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[i.toNat]!
    unless (`DARCIV).isPrefixOf origin || (`DARCIVContinuum).isPrefixOf origin do continue
    unless getOriginalConstKind? env name == some .thm &&
      (`DARCIV).isPrefixOf name && !name.isInternal && !name.hasMacroScopes do continue
    let some loc ← findDeclarationRanges? name | continue
    let ty ← Meta.ppExpr info.type
    let row := Json.mkObj [
      ("theorem", toJson name.toString), ("module", toJson origin.toString),
      ("statement", toJson ty.pretty), ("start_line", toJson loc.selectionRange.pos.line),
      ("end_line", toJson loc.range.endPos.line), ("end_column", toJson loc.range.endPos.column)]
    IO.println row.compress
