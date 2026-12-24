module

public import Lean

public section

/-! # Dependencies of the manuscript proofs

Load theorem bodies, including private proofs, in an environment
separate from the development. Each entry checks reachability through
declaration values. Merely importing the lemma or mentioning it in a
declaration's type does not add its body to this graph.

Several arguments take an earlier theorem as a parameter. In those
cases the check starts at the caller that supplies the parameter.
This is a regression test. It cannot by itself decide equivalence of
mathematical arguments or detect an irrelevant use of a theorem. -/

open Lean

/-- Manuscript order, public theorem and the results its proof uses. -/
def results : List (String × Name × List Name) := [
  ("thm:cost", `Paper.cost_preserving, [`deterministic_cost_and_marginals, `Runtime.Reduction.signed_spec]),
  ("cor:marginals", `Paper.exact_marginals, [`deterministic_cost_and_marginals, `RuntimeMarginal.signed_to_marginals]),
  ("thm:face", `Paper.face_preserving, [`deterministic_face]),
  ("thm:prize", `Paper.prize_preserving, [`deterministic_prize]),
  ("lem:form", `Paper.auxiliary_form, [`Runtime.ExecAuxiliary.Average.machine,
    `Runtime.ExecAuxiliary.Average.combines, `Runtime.Preserve.contained]),
  ("lem:frame", `Paper.frame, [`ExecFrame.machine]),
  ("lem:marked", `Paper.marked_edges, [`Runtime.MarkedRun.with_refinement, `Runtime.MarkedRun.resolved]),
  ("lem:half", `Paper.halving, [`ExecAdaptive.machine_and_halving, `halving_of_spanner, `ExecAdaptive.machine]),
  ("lem:midpoint", `Paper.midpoint, [`Midpoint.Program.deletion_le_value, `Midpoint.Program.value_midpoint]),
  ("lem:root", `Paper.root_bound, [`Midpoint.Program.root_bound_verified]),
  ("lem:essential", `Paper.essential_chords, [`Chords.Data.Feasible.essential]),
  ("lem:clusters", `Paper.cluster_bound, [`Chords.Data.Feasible.clusters]),
  ("lem:opt", `Paper.approximate_value, [`Runtime.ExecPrize.opt_machine])]

def checkLabels (env : Environment) : IO Unit := do
  let expected := results.map (·.1)
  let names := results.map (·.2.1)
  unless names.eraseDups.length == 13 && expected.eraseDups.length == 13 &&
      results.length == 13 do
    throw <| IO.userError "Expected 13 distinct statements and labels"
  let file : System.FilePath := "../manuscript/main.tex"
  if ← file.pathExists then
    let source ← IO.FS.readFile file
    let labels := ((source.splitOn "\\label{").drop 1).filterMap fun piece =>
      let label := (piece.splitOn "}").headD ""
      if ["thm:", "lem:", "cor:"].any (fun tag => label.startsWith tag) then some label else none
    unless labels == expected do
      throw <| IO.userError "Manuscript labels differ from the statement list"
    IO.println "Matched all 13 TeX labels in manuscript order."
  else
    IO.println "Standalone Lean project. Checking the embedded manuscript index."
  let text ← IO.FS.readFile "Statements.lean"
  let listed := (text.splitOn "\n").filterMap fun line =>
    if line.startsWith "theorem " then
      some (`Paper ++ ((line.splitOn " ")[1]!).toName)
    else none
  unless listed == names do
    throw <| IO.userError "Statements.lean differs from the manuscript index"
  for (label, name, deps) in results do
    for n in name :: deps do
      unless (env.find? (`ThinTrees ++ n)).any (fun c => c.isTheorem) do
        throw <| IO.userError s!"Missing Lean theorem {n} for {label}"
  IO.println s!"Checked Lean theorem names for {results.length} manuscript labels."

def required : List (Name × List Name) := results.map (·.2) ++ [
  -- The spanner estimate is proved in the specialized development.
  (`LS.lightSpanner, [`LS.of_scale, `LS.greedy, `LS.Profile.band, `LS.Profile.initial,
    `LS.route_of_tests, `LS.sum_scales, `LS.scaleProof, `LS.potential_bounds, `LS.pay_scale]),
  (`LS.pay_scale, [`LS.pay_cover, `LS.potential_budget, `LS.rebalance, `LS.balanced,
    `LS.at_tiles, `LS.band_dense, `LS.local_bound, `LS.pay_tiles, `LS.Coarse.cores,
    `LS.Coarse.residual, `LS.leaves_le, `LS.charge_paths, `LS.charge_neighborhoods]),
  (`LightSpanner.input, [`Chords.Data.Road.sources, `Chords.Data.Road.lift]),
  (`LS.sourceOracle, [`LS.source_spec, `Runtime.runs_iff, `Chords.Data.Road.sources,
    `Chords.Data.Feasible.sparse_oracle, `Turing.MultiTapeTM.ComputableInPolyTime.dedup]),
  (`Midpoint.Program.root_bound_verified, [`LS.lightSpanner, `LightSpanner.input,
    `Midpoint.Program.root_bound]),
  (`ExecAdaptive.machine, [`LS.lightSpanner, `LightSpanner.input]),
  (`prize_preserving, [`LS.lightSpanner, `LightSpanner.input]),
  (`manuscript, [`LS.lightSpanner, `LightSpanner.input]),
  (`deterministic_algorithms, [`LS.lightSpanner, `LightSpanner.input]),
  (`deterministic_prize, [`LS.lightSpanner]),
  (`deterministic_cost_and_marginals, [`LS.lightSpanner]),
  -- The polynomial-time signing machine must be used in both proofs.
  (`Discrepancy.polySigning_exists, [`OAI.CurrentKS.deterministic_rank_one_signing,
    `OAI.CurrentKS.originalMachine_polynomial, `Discrepancy.KS.of_stack,
    `Discrepancy.KS.encode_spec, `Discrepancy.KS.encode_time, `Discrepancy.KS.admissible,
    `Discrepancy.KS.bound, `KSStack.run_time]),
  (`manuscript, [`Discrepancy.rankOneSigning, `Discrepancy.polySigning_exists]),
  (`deterministic_face, [`Discrepancy.polySigning_exists, `signing_parameters]),
  (`deterministic_algorithms, [`Discrepancy.polySigning_exists, `signing_parameters]),
  -- Theorems 1.1, 1.3 and 1.4 and Corollary 1.2
  (`manuscript, [`cost_of_rounding, `cost_iff_marginals, `face_preserving,
    `prize_of_spanner, `CostRounding.rational_marginals]),
  (`face_preserving, [`auxiliary_form, `Frame.frame_precision]),
  (`auxiliary_form, [`Marked.Instance.marked]),
  (`prize_of_spanner, [`halving_of_spanner]),
  -- The real argument uses the bisection lemma. The rational algorithm
  -- instantiates its optimization guarantee with the solver parameters.
  (`halving_of_spanner, [`Midpoint.Program.canChoose, `Midpoint.Program.root_bound,
    `Midpoint.Program.Data.estimate]),
  (`Midpoint.Program.root_bound, [`Chords.Data.Feasible.essential, `Chords.Data.Feasible.clusters]),
  (`MoveSearch.algorithmic_half, [`Midpoint.Program.canChoose, `Midpoint.Program.root_bound,
    `Midpoint.Program.Data.optimize_correct]),
  (`Runtime.ExecPrize.opt_correct, [`Midpoint.Program.Data.opt, `ExecTemplate.Represents.gls]),
  (`Runtime.ExecPrize.explicit_half, [`MoveSearch.algorithmic_half, `ExecTemplate.build_spec_general,
    `ExecTemplate.Represents.gls, `ExecTerminal.dkv]),
  (`from_face_machine, [`Runtime.ExecPrize.explicit_half, `PrizeAlgorithm.Half.solve_spec,
    `Runtime.ExecPrize.agreement, `Runtime.ExecPrize.run_time, `Runtime.Reduction.signed_spec,
    `RuntimeMarginal.signed_to_marginals]),
  -- Binary implementation of Sections 1 to 3. A second path checks
  -- the standalone result when the caller uses a more detailed lemma.
  (`deterministic_algorithms, [`Runtime.faceTree_spec, `Runtime.ExecPrize.joint,
    `Runtime.ExecPrize.Guarantees.real_results, `face_limit, `prize_limit,
    `cost_of_rounding, `cost_iff_marginals]),
  (`deterministic_cost_and_marginals, [`deterministic_algorithms,
    `Runtime.Reduction.signed_time, `RuntimeMarginal.distribution_time]),
  (`deterministic_prize, [`ExecOracle.Machine.total, `Runtime.CutPrize.correct,
    `Runtime.CutPrize.zero_cost, `Runtime.StrongMachine.obtain_machine, `KSStack.run_time,
    `OAI.AlgorithmicThinTrees.algorithmic_strong_thin_trees,
    `Runtime.CutPacking.reference_spec, `Runtime.CutPacking.reference_time,
    `Runtime.CutPacking.reference_support,
    `Runtime.ExecSearch.solve_unit, `PrizeAlgorithm.Half.solve_spec_with_tree, `cut_prize_limit]),
  (`deterministic_face, [`Runtime.faceTree_spec, `Runtime.Outer.run_time]),
  (`Runtime.faceTree_spec, [`Runtime.ExecAuxiliary.auxiliary_form,
    `Runtime.ExecSites.generate_spec, `Runtime.ExecSites.generate_time,
    `Runtime.Preserve.good, `Runtime.Preserve.contained, `Runtime.Outer.face,
    `Runtime.Auxiliary.progress, `ExecSigning.candidate, `ExecSigning.rotate_time]),
  (`Runtime.ExecAuxiliary.Average.auxiliary_form, [`Runtime.ExecAuxiliary.Average.machine,
    `Runtime.ExecAuxiliary.auxiliary_form, `Runtime.Preserve.contained]),
  (`Runtime.ExecSites.generate_spec, [`Runtime.ExecSites.restart_spec,
    `Runtime.ExecSites.choice_eq, `Refined.Prices.split, `Refined.pruned]),
  (`Runtime.buildForm_spec, [`Runtime.Attempt.good]),
  (`Runtime.buildForm_time, [`Runtime.Attempt.run_time]),
  (`Runtime.Attempt.good, [`Runtime.Series.order_eq, `Runtime.Series.term_bound,
    `Runtime.Series.panels_eq, `Runtime.TriangleScan.correct, `Runtime.Centers.metric_spec]),
  (`Runtime.Centers.metric_spec, [`Runtime.MarkedRun.choice_spec]),
  (`Runtime.MarkedRun.machine, [`Runtime.MarkedRun.choice_spec, `Runtime.MarkedRun.run_time]),
  (`Runtime.MarkedRun.with_refinement, [`Runtime.MarkedRun.machine, `Runtime.ExecSites.changeAt_general]),
  (`ExecSigning.candidate, [`Bundle.repack_spec, `Frame.expression_frame]),
  (`ExecFrame.machine, [`Frame.expression_frame, `ExecFrame.run_time]),
  (`Runtime.ExecPrize.joint, [`ExecAdaptive.supplied, `Runtime.ExecPrize.prize_spec,
    `Runtime.ExecPrize.specializes, `Runtime.ExecPrize.half_specialization,
    `Runtime.ExecPrize.search_time, `Runtime.ExecPrize.prize_time,
    `Runtime.Reduction.cost_and_marginals]),
  (`Runtime.ExecPrize.prize_spec, [`PrizeAlgorithm.Half.solve_spec]),
  (`Runtime.ExecPrize.half_specialization, [`Runtime.TightSearch.independent_iff]),
  (`ExecAdaptive.supplied, [`ExecAdaptive.supplied_path, `ExecAdaptive.correct]),
  (`ExecAdaptive.machine, [`ExecAdaptive.correct, `ExecAdaptive.total]),
  (`ExecAdaptive.correct, [`Midpoint.Program.canChoose, `Midpoint.Program.root_bound,
    `Midpoint.Program.Data.opt, `Midpoint.Program.terminal_dkv,
    `ExecTemplate.Represents.gls, `ExecTerminal.dkv]),
  (`Midpoint.Program.canChoose, [`Midpoint.Program.value_midpoint]),
  (`Midpoint.Program.terminal_dkv, [`Midpoint.Program.deletion_le_value]),
  (`Runtime.ExecPrize.opt_machine, [`Runtime.ExecPrize.opt_correct, `Runtime.ExecPrize.opt_time]),
  (`RuntimeMarginal.signed_to_marginals, [`Marginal.collect_correct, `RuntimeMarginal.distribution_spec]),
  (`Runtime.Reduction.signed_spec, [`CostLP.augmented, `CostLP.cost_and_cuts]),
  (`Runtime.Reduction.cost_and_marginals, [`Runtime.Reduction.signed_spec,
    `RuntimeMarginal.signed_to_marginals])]

def reachable (graph : NameMap (Array Name)) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut work := #[root]
  -- Each expansion removes an unseen vertex. Duplicate queue entries
  -- have no successors. Bound all pops by one plus the number of edges.
  let mut fuel := graph.foldl (fun n _ ns => n + ns.size) 1
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let v := work.back!
    work := work.pop
    unless seen.contains v do
      seen := seen.insert v
      if let some ns := graph.find? v then
        for n in ns do
          if graph.contains n && !seen.contains n then work := work.push n
  return seen

/-- Axiom checks alone cannot detect an added hypothesis. Check the
binders of the public theorems as well as the proof dependencies. -/
def checkPremises (env : Environment) : IO Unit := do
  let closed := [
    `Paper.cost_preserving, `Paper.exact_marginals, `Paper.face_preserving,
    `Paper.prize_preserving, `Paper.auxiliary_form, `Paper.frame, `Paper.marked_edges,
    `Paper.halving, `Paper.midpoint, `Paper.root_bound, `Paper.approximate_value,
    `face_preserving, `deterministic_face, `Discrepancy.polySigning_exists,
    `Discrepancy.rankOneSigning, `LS.lightSpanner, `LS.scaleProof, `LS.sourceOracle,
    `Midpoint.Program.root_bound_verified, `ExecAdaptive.machine, `ExecAdaptive.machine_and_halving,
    `prize_preserving, `Runtime.CutPrize.zero_cost,
    `manuscript, `cost_and_marginals, `deterministic_algorithms, `deterministic_prize,
    `deterministic_cost_and_marginals, `uniform_cost_and_marginals,
    `from_face_machine, `algorithms_with_libraries, `algorithms_with_machine_bounds]
  for n in closed do
    let some decl := env.find? (`ThinTrees ++ n) | throw <| IO.userError s!"Missing {n}"
    unless decl.isTheorem && !decl.type.isForall do
      throw <| IO.userError s!"Unexpected hypotheses in {n}"
    if n == `LS.lightSpanner && !decl.type.isConstOf `ThinTrees.LightSpanner then
      throw <| IO.userError "Expected the original network estimate"
  IO.println s!"Checked {closed.length} theorem statements for external hypotheses."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Statements}] {} (level := .private) (loadExts := false)
  checkLabels env
  checkPremises env
  let mut graph : NameMap (Array Name) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ThinTrees).isPrefixOf mod || mod == `VerifiedLibraries || mod == `Statements ||
        (`specialized_le_solomon).isPrefixOf mod ||
        mod == `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy ||
        (`OAI.Analysis.MatrixSigning).isPrefixOf mod ||
        (`OAI.Combinatorics.ThinTrees).isPrefixOf mod then
      for c in data.constants do
        if let some v := c.value? (allowOpaque := true) then
          graph := graph.insert c.name v.getUsedConstants
  -- Theorem 1.4 must obtain its tour without the face routine of Theorem 1.3.
  let prize := reachable graph `ThinTrees.Paper.prize_preserving
  for n in [`Paper.face_preserving, `deterministic_face, `face_preserving, `Runtime.faceTree,
      `Runtime.faceTree_spec, `Runtime.ExecPrize.tree, `Runtime.Reduction.FaceCorrect] do
    let name := `ThinTrees ++ n
    unless graph.contains name do throw <| IO.userError s!"Unknown face dependency {name}"
    if prize.contains name then throw <| IO.userError s!"Theorem 1.4 uses {name}"
  IO.println "Checked that Theorem 1.4 is independent of the face routine in Theorem 1.3."
  let mut failures := 0
  let mut count := 0
  for (root, ds) in required do
    let paths := reachable graph (`ThinTrees ++ root)
    for d in ds do
      count := count + 1
      let target := if (`OAI).isPrefixOf d || (`Turing).isPrefixOf d then d else `ThinTrees ++ d
      unless paths.contains target do
        failures := failures + 1
        IO.eprintln s!"Missing proof dependency {root} → {d}"
  if failures > 0 then throw <| IO.userError s!"{failures} dependency checks failed"
  IO.println s!"Checked {count} dependencies in Lean proof bodies."
