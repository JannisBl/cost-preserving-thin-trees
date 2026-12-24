module

public import Statements
public import Lean.Util.CollectAxioms

public meta section

/-! Batch the axiom walk over the entire imported project. This uses
the same Lean traversal as the individual reports in Audit.lean and
loads private theorem bodies as well. The results are for reporting
only and are never imported by the mathematical development. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut files : Nat := 0
  let mut modules : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ThinTrees).isPrefixOf mod || mod == `VerifiedLibraries || mod == `Statements ||
        (`specialized_le_solomon).isPrefixOf mod ||
        (`OAI.Analysis.MatrixSigning).isPrefixOf mod ||
        (`OAI.Combinatorics.ThinTrees).isPrefixOf mod then
      files := files + 1
      modules := modules.insert mod
      for ci in data.constants do
        names := names.push ci.name
  if files == 0 || names.isEmpty then throwError "No Lean declarations found"
  -- A new source file must also be reachable from the entry point.
  for modPrefix in [`ThinTrees, `specialized_le_solomon] do
    for entry in ← (modPrefix.toString : System.FilePath).readDir do
      if entry.path.extension == some "lean" then
        let some stem := entry.path.fileStem | throwError "Invalid module file {entry.path}"
        unless modules.contains (modPrefix ++ stem.toName) do
          throwError "Module missing from the audit: {entry.path}"
  let pinned ← IO.FS.readFile "Vendor/modules.txt"
  for path in pinned.splitOn "\n" do
    if (path.startsWith "OAI/Analysis/MatrixSigning/" ||
        path.startsWith "OAI/Combinatorics/ThinTrees/") && path.endsWith ".lean" then
      let mod := ((path.dropEnd 5).toString.replace "/" ".").toName
      unless modules.contains mod do
        throwError "OpenAI module missing from the audit: {path}"
  -- Include named results from external libraries. Resolve the short
  -- names in Audit.lean under its single open namespace, ThinTrees.
  let projectCount := names.size
  let source ← IO.FS.readFile "Audit.lean"
  for line in source.splitOn "\n" do
    if line.startsWith "#print axioms " then
      let raw := (line.drop "#print axioms ".length).toString.trimAscii.toString.toName
      let localName := `ThinTrees ++ raw
      let decl := if env.contains localName then localName else raw
      unless env.contains decl do throwError "Unknown audit declaration {decl}"
      names := names.push decl
  if names.size == projectCount then throwError "No named audit results"
  let req : CollectAxioms.Request := {
    imports := env.header.imports
    searchPath := (← searchPathRef.get).toArray
    consts := names
  }
  let reports ← CollectAxioms.handleRequest req {}
  if reports.size != names.size then throwError "Incomplete axiom report"
  for decl in names, axioms in reports do
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"Checked {projectCount} declarations in {files} modules."
  for i in [projectCount:names.size] do
    let ax := String.intercalate ", " (reports[i]!.toList.map toString)
    logInfo m!"'{names[i]!}' depends on axioms: [{ax}]"
