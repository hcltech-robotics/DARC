import DARCIII

/-! Export the names, types and source locations from the compiled Part III library. -/
open Lean

run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[i.toNat]!
    unless (`DARCIII).isPrefixOf origin do continue
    unless getOriginalConstKind? env name == some .thm &&
      (`DARC.Optimisation).isPrefixOf name && !name.isInternal && !name.hasMacroScopes do continue
    let some loc ← findDeclarationRanges? name | continue
    let ty ← Meta.ppExpr info.type
    let row := Json.mkObj [
      ("theorem", toJson name.toString), ("module", toJson origin.toString),
      ("statement", toJson ty.pretty), ("start_line", toJson loc.selectionRange.pos.line),
      ("end_line", toJson loc.range.endPos.line), ("end_column", toJson loc.range.endPos.column)]
    IO.println row.compress
