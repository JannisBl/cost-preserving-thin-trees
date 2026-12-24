# Guide to the proofs

The [statement index](README.md#manuscript-results) links each numbered result to
[Statements.lean](Statements.lean). This guide maps the definitions, intermediate
proofs and runtime analyses used in those statements. For the differences between
the manuscript and formalization, see [the comparison](#assumptions-and-differences-from-the-manuscript).

## Reading the results

[Statement.lean](ThinTrees/Statement.lean) uses a nonempty vertex set
`Fin n` in the main theorems and separately indexed edges in `Fin m`,
allowing parallel edges. A cut is a Boolean coloring. The tree polytope
is the convex hull of spanning tree indicators. The minimal face is the
intersection of all closed faces containing the point.

### The deterministic theorem

[VerifiedLibraries.lean](VerifiedLibraries.lean) imports the [standalone proof of Theorem 1.4](ThinTrees/CutPrize.lean) and proves the other three results below.

| Statement | What to open |
|---|---|
| Theorem 1.1 and Corollary 1.2 | `deterministic_cost_and_marginals` gives a tree for every signed rational cost vector and a distribution with positive rational weights on at most `max 1 m` trees. |
| Theorem 1.3 | `deterministic_face` has no hypotheses and uses [verifiedSigning](ThinTrees/KSVerified.lean). |
| Theorem 1.4 | `deterministic_prize` takes a point in the independence polytope with mass at least one on each nontrivial cut, an independence oracle and any rational accuracy in (0,1). |

[Runtime.end_to_end](ThinTrees/ExecMachines.lean) fixes the same
routines for the signed-cost reduction. In [ExecPrize.Guarantees](ThinTrees/ExecJoint.lean),
`general` is an auxiliary two-vector prize guarantee, `total` bounds the full adaptive execution,
and `same` identifies the half-prize call with this routine at
`x = d = z` and `η = 1/2`. The `algorithms` field gives
[Reduction.Verified](ThinTrees/RuntimeValid.lean). Its four pairs of
fields state correctness and polynomial time for the same functions
producing the face tree, the specialized independent set, the signed
tree and the distribution. [ExecPrize.Conclusions](ThinTrees/ExecLimit.lean)
passes from these machines to real data without changing the constants.

### Other entry points

The project also contains a mathematical proof and separate accounting
results for individual operations and oracle queries.

* `manuscript` gives the face and auxiliary prize results with uniform constants,
  then the signed cost and exact marginal results with the same thinness
  constant. For the prize bound the constant is `K / η^20`. The marginal
  weights can be chosen rational for rational input. The support has at
  most `max 1 m` trees.
* [face_with_libraries](VerifiedLibraries.lean) uses the verified matrix signing procedure.
  [FaceResults](ThinTrees/LibraryFace.lean) proves face membership and
  simultaneous thinness for the same output tree. It bounds the initial
  records by `2*m*n` and the charged work by a fixed power of the base
  input length plus two.
* [algorithms_with_libraries](VerifiedLibraries.lean) links all four
  algorithms to fixed solvers. [QueryRun](ThinTrees/LibraryQueries.lean)
  records face, prize, signed-cost and exact-marginal guarantees with a
  common exponent. It counts each numerical controller call. It also
  retains the adaptive prize transcript, including repeated calls.
  `joint` covers every signed rational objective and the adaptive
  marginal computation. Its `Guarantee` specifies the distribution,
  including positive rational weights and exact means.
* [algorithms_with_ledger](VerifiedLibraries.lean) additionally counts
  the work assigned to each numerical call. It still requires
  [Library.Accounts](ThinTrees/LibraryAlgorithms.lean). The ledger has
  to describe the actual work of the same fixed routines.
* [algorithms](ThinTrees/Algorithms.lean) specializes the rational
  construction to fixed implementations of signing and optimization.
  Its `Runs` field leads to [BoundedRun](ThinTrees/BoundedAlgorithm.lean).
  Read `face_work` for the face method, `prize_work` for independent sets
  and `joint` for signed costs and exact marginals. The last field
  handles **every** signed rational cost vector. The theorem also
  gives the real conclusions with the same constants via
  [BoundedFamily.real_results](ThinTrees/CommonBound.lean).
* `rational_ingredients` gives one choice of the face constant and halving
  threshold for all graphs. [PrizeGuarantee](ThinTrees/PrizeOracle.lean)
  specifies the prize algorithm for every rational accuracy in (0,1),
  including the number of independence queries. Specializing to η = 1/2
  gives the signed cost and marginal [Guarantee](ThinTrees/PrizeReduction.lean).
* `uniform_cost_and_marginals` puts the real and rational guarantees
  together with one common constant.

### Deterministic signing with constant 40

[KSVerified](ThinTrees/KSVerified.lean) instantiates the signing interface
using [OpenAI’s deterministic rank-one signing theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/MatrixSigning/Main.lean).
The proof uses classical choice to fix a single machine and polynomial
clock for all dimensions. It proves the existence and running time of
a deterministic algorithm. The Lean definition itself is noncomputable.

1. [KSEncode](ThinTrees/KSEncode.lean) converts the binary rational lists
   to the escaped, row-major encoding of rational complex matrices, with
   zero imaginary parts. Empty families return an empty answer directly.
2. [KSBound](ThinTrees/KSBound.lean) proves admissibility and transfers the
   complex operator-norm estimate to real quadratic forms simultaneously
   for every valid variance bound.
3. [KSStack](ThinTrees/KSStack.lean) simulates each transition by finite
   dispatch and bit-list operations. Each stack grows by at most one bit
   per tick. [KSAdapter](ThinTrees/KSAdapter.lean) runs the simulation for
   the full polynomial clock, giving a total multitape time bound even
   outside the correctness domain.
4. [PackingScale](ThinTrees/PackingScale.lean) derives `b ≥ 2` from the
   large-packing test. For `r = t^(-1/24)` and `δ = b^(-2)` we have
   `δ ≤ r²` and `δ ≤ 1/4`. Thus the square root of
   `(3r² + δ)(1 + δ)` is at most `9r/4`, and the error after multiplying
   by 40 and adding δ stays below the original allowance `100r`.

### Specialized light-spanner estimate

[LS.lightSpanner](specialized_le_solomon/Main.lean) proves
[LightSpanner](ThinTrees/LightSpanner.lean), the case of
[Le and Solomon, Theorem 1.10(2)](https://arxiv.org/pdf/2008.10582#page=11)
where the oracle can return all distinct source edges. The proof uses
one power of the logarithm. See the [proof outline](specialized_le_solomon/README.md)
for the potential argument and the specialized clustering step.
[LightSpanner.input](ThinTrees/Light.lean) applies it after contracting
zero-length links and subdividing edges. The spanner enters the prize
analysis through the root bound. The deterministic machine never
constructs the auxiliary graph or the spanner. Independently,
[LS.sourceOracle](specialized_le_solomon/SourceOracle.lean) proves the
manuscript's claim that returning the distinct source edges takes
polynomial time on the supplied query.

## Proof map

Names are relative to the `ThinTrees` namespace. The table describes the
mathematics. The next table gives the machine proofs of the algorithmic lemmas.

| TeX label | Lean proof and main steps |
|---|---|
| `thm:cost` | [cost_of_rounding](ThinTrees/Reduction.lean) uses the capped LP, tilted prices, half-prize rounding and exchange completion. [CostLP.Components.construction](ThinTrees/CostConstruction.lean) composes the signed primal and dual LP, reconstructs the product for the LP solution via minimum cuts, and verifies the oracle used for marginals. |
| `cor:marginals` | [cost_iff_marginals](ThinTrees/Marginals.lean) uses separation. [CostRounding.rational_marginals](ThinTrees/Rational.lean) gives a rational basic solution. [Marginal.compute_correct](ThinTrees/MarginalAlgorithm.lean) verifies the recorded-column algorithm. |
| `thm:face` | [rational_face](ThinTrees.lean) uses the [tight-set decomposition](ThinTrees/ProductRank.lean), [initial packing with rational floors](ThinTrees/FaceRoutine.lean), [joint signing and repacking](ThinTrees/Repacking.lean) and [stopping rule](ThinTrees/Stopping.lean). [face_limit](ThinTrees/FaceLimit.lean) approximates inside the original face and takes a constant subsequence of trees. |
| `thm:prize` | [CutPrize.correct](ThinTrees/CutPrize.lean) uses [zero_cost](ThinTrees/CutPrize.lean#L123) for the reference tree and [Half.solve_spec_with_tree](ThinTrees/PrizeConstruction.lean) for the tour, grid, odd-coordinate moves and doubling search. [cut_prize_limit](ThinTrees/CutPrize.lean) approximates x, p and η simultaneously, preserving the unit cut bounds and fixing one output along a subsequence. |
| `lem:form` | [auxiliary_of_responses](ThinTrees/Auxiliary.lean) uses [centers](ThinTrees/FormCenters.lean), [matrix responses](ThinTrees/FormOracle.lean), [Taylor tests](ThinTrees/FormResponse.lean), [adaptive restarts](ThinTrees/Restarts.lean), [averaging](ThinTrees/FormAverage.lean) and pruning. |
| `lem:frame` | [Frame.frame](ThinTrees/Frame.lean) uses the determinant potential, tree minors and whitening. [Frame.frame_precision](ThinTrees/FramePrecision.lean) and [Frame.rational_block](ThinTrees/RationalBlock.lean) use rational elimination and bisection. |
| `lem:marked` | [Refined.marked_or_split](ThinTrees/MarkedTests.lean) checks both alternatives using the chosen cyclic matchings and ball cuts. [Marked.Instance.marked](ThinTrees/MarkedPacking.lean) proves the estimates using majority radii, groups and integrated cuts. [Refined.Failed.split_at](ThinTrees/Restarts.lean) ties the split to the failed test. |
| `lem:half` | [halving_of_spanner_and_estimator](ThinTrees/ProgramHalving.lean) combines root, midpoint and terminal estimates. [MoveSearch.algorithmic_half](ThinTrees/AlgorithmicHalf.lean) verifies adaptive sign selection. [PrizeAlgorithm.half_of_oracles](ThinTrees/AlgorithmicRoutine.lean) instantiates the rational programs. [ExecAdaptive.machine_and_halving](ThinTrees/ExecAdaptiveLibrary.lean) proves both versions with one threshold for the prize guarantee. |
| `lem:midpoint` | [Midpoint.Program.canChoose](ThinTrees/Midpoint.lean) averages child solutions. [deletion_le_value](ThinTrees/MidpointDeletion.lean) handles complete assignments by duality. |
| `lem:root` | [Midpoint.Program.root_bound_verified](ThinTrees.lean) applies [root_bound](ThinTrees/RootProgram.lean) with [LS.lightSpanner](specialized_le_solomon/Main.lean). It combines useful symbols, grid rows, dyadic bins and chord estimates. [LS.sourceOracle](specialized_le_solomon/SourceOracle.lean) verifies the sparse oracle. |
| `lem:essential` | [Chords.Data.Feasible.essential](ThinTrees/Essential.lean) bounds the length of every alternative walk using the discounted chords. |
| `lem:clusters` | [Chords.Data.Feasible.clusters](ThinTrees/Clusters.lean) projects onto representatives and bounds the determinant of the residual. |
| `lem:opt` | [Midpoint.Program.Data.opt](ThinTrees/OptEllipsoid.lean) proves the additive error. [verifiedSolvers](ThinTrees/LibraryNumerical.lean) supplies the numerical routines on the rational instances. The analysis uses [integer separation](ThinTrees/IntegerOracle.lean), [rational logarithms](ThinTrees/LogSeries.lean), the [log-determinant gradient](ThinTrees/OptGradient.lean), interior bounds and bisection. [Ordered separation](ThinTrees/OptOrdered.lean) uses [symmetric elimination](ThinTrees/OptSymmetric.lean) and [exact rational separating planes](ThinTrees/OptPSDCut.lean) before the entropy tests. |

### Machine proofs of the lemmas

| Label | Entry point and connection to the enclosing proof |
|---|---|
| `lem:form` | [Runtime.ExecAuxiliary.Average.machine](ThinTrees/ExecAuxiliaryAverage.lean) takes just the graph and tree masks. It returns the decomposition, pruned graphs with original labels, rational matrix and packed tree masks. [Combines](ThinTrees/ExecAuxiliaryAverage.lean#L58) covers every choice of one spanning tree per retained quotient, including those made after signing. [Correct](ThinTrees/ExecAuxiliaryOutput.lean) spells out the PSD inequalities, the simultaneous cut bound and the loss of at most `205 t^(7/8)` trees. [large](ThinTrees/ExecAuxiliary.lean) extracts the data actually signed. |
| `lem:frame` | [ExecFrame.machine](ThinTrees/ExecFrameLibrary.lean) constructs rational coordinates to any requested bit precision. [local_block](ThinTrees/ExecFrame.lean) connects these coordinates to the signing data. Both paths use `Frame.expression_frame`. |
| `lem:marked` | [Runtime.MarkedRun.machine](ThinTrees/ExecMarked.lean) takes arbitrary ordered oriented marks with rational radii and distances. It returns the site test authorizing a refinement or the weighted expressions. [with_refinement](ThinTrees/ExecMarkedSplit.lean) returns the prescribed split at the reported quotient with updated strengths and exactly one additional quotient for all sufficiently large packings. The standalone lemma and the metric response both use [choice_spec](ThinTrees/ExecMarkedChoice.lean). |
| `lem:half` | [ExecAdaptive.machine](ThinTrees/ExecAdaptiveLibrary.lean) bounds the whole interaction with an arbitrary supplier of legal moves. [supplied](ThinTrees/ExecSupplied.lean) proves that the rank-based move search produces such a path and applies the same `ExecAdaptive.correct` theorem. |
| `lem:opt` | [Runtime.ExecPrize.opt_machine](ThinTrees/ExecOptLibrary.lean) takes a bit precision and constructs the program and its separating procedures. [opt_correct](ThinTrees/ExecOpt.lean) also accepts a binary rational tolerance directly. The standalone and halving proofs use `Midpoint.Program.Data.opt`. |

The other four lemmas give analytic inequalities. The halving proof uses
both parts of `lem:midpoint` and `lem:root`. The root bound uses
`lem:essential` and `lem:clusters`.

## Query counts and work bounds

In the algorithm modules a graph has `n+1` vertices and `m` indexed edges.
The grounded matrices have dimension `n`. [BinaryInput](ThinTrees/BinaryInput.lean)
encodes the two counts, endpoints, signed numerator magnitudes and
positive denominators with continuation bits. The delimiter lemmas
recover fields even when another field follows. A spanning tree has
`n` edges, so `n ≤ m` on every feasible input. The base bound therefore
also works when `n = m = 0`. [queries_binary](ThinTrees/LibraryQueries.lean)
derives the four bounds from the lengths of these bit strings. Only
prize rounding adds `⌈1/η⌉` to the length, as in the theorem.

For the intermediate bounds, [Marginal.bits](ThinTrees/MarginalOracle.lean)
takes the largest binary length of a numerator magnitude or denominator.
[Time.Poly](ThinTrees/TimePoly.lean) builds polynomial bounds from fixed
constants, the input length, addition and multiplication. Its
`power_bound` lemma gives a fixed exponent on the input size plus two.

| Result | Size used in the bound | Where to inspect the computation |
|---|---|---|
| Face-preserving tree | `n+1 + m + bits x` | [guardedFace](ThinTrees/BoundedAlgorithm.lean), [Procedures.expanded_charged](ThinTrees/ExpandedWork.lean) |
| Prize-preserving independent set | Dimensions, widths of `x,d,p,η`, and `⌈1/η⌉` | [inputSize](ThinTrees/PrizeScales.lean), [Half.numerical_execution](ThinTrees/PrizeNumerical.lean) |
| One signed objective | `n+1 + m + bits x + bits c` | [signedWork](ThinTrees/ExpandedSigned.lean), [TableSolver.input](ThinTrees/CostTimeSolver.lean) |
| Exact marginals | `n+1 + m + bits x` | [actualMasterWork](ThinTrees/ExpandedWork.lean), [Verified](ThinTrees/MarginalTimeAlgorithm.lean) |

### Face and auxiliary form

1. The [ordered cut searches](ThinTrees/ProductPrepareTime.lean) recover
   the tight-set product. The procedure uses integer capacities. It
   records the initial copies, their assignment and gluing. The bound
   on the initial record count is `2*m*n`. The denominator used to
   scale a minimum-cut instance does not determine the number of copies.
   [ForestCopies](ThinTrees/ForestCopies.lean) proves the equivalence
   of integer capacities and explicitly indexed copies. The partition
   procedure is an adaptive tree of graphic independence tests. Its
   work includes constructing the copies, inspecting the actual
   queries for repeated labels and projecting the output forests.
   [MatroidPartition.calls](ThinTrees/MatroidPartition.lean) identifies
   the procedure used in feasibility tests, complete packings and
   maximum forest unions.
2. [Proposal.propose](ThinTrees/CheckedProposal.lean) tests integer
   inequalities, constructs the sites and their rational rates, and
   enters the [restart loop](ThinTrees/CheckedRestart.lean). The uniform
   cutoff occurs only in the proof that large packings succeed.
   An interrupted attempt counts its last query. Each split strictly
   increases the number of quotients, so there are at most `n` splits.
3. [RoundProgram](ThinTrees/RoundProgram.lean) computes the integer
   horizon and least sufficient Taylor degree. [FormSeriesBound](ThinTrees/FormSeriesBound.lean)
   bounds the rational evaluation at every valid history prefix.
   [CheckedResponse](ThinTrees/CheckedResponse.lean) checks a violating
   triangle or uses the dyadic center classes. The matching uses
   [sorted top halves and majority radii](ThinTrees/MarkedGroups.lean),
   [squared group scores and cyclic shifts](ThinTrees/MarkedPairs.lean).
   [FormTimeChosen](ThinTrees/FormTimeChosen.lean) relates the selected
   pairs to the rational tests.
4. [BatchVerdict](ThinTrees/BatchVerdict.lean) checks attained balls
   and the demands of the chosen pairs. [SiteVerdict](ThinTrees/SiteVerdict.lean)
   runs the ordinary deletion LP and its one-site variants, rounds a
   violating answer deterministically, and checks the resulting shores.
   [DemandTimeSolver](ThinTrees/DemandTimeSolver.lean) uses a nonsingular
   active basis and Cramer's rule to bound answer widths.
5. Only a complete history reaches [averaging and pruning](ThinTrees/SigningTimePrune.lean).
   The guarded driver checks `2*b ≥ t` before the joint [signing query](ThinTrees/SigningTimeQuery.lean).
   [Picker.execute](ThinTrees/SigningTimeExecution.lean) keeps a starting tree
   for the stopping rule. [CheckedWork](ThinTrees/CheckedWork.lean) and
   [ExpandedWork](ThinTrees/ExpandedWork.lean) include rejected proposals
   and both face calls at each signed LP optimum.

### Prize, cost and marginals

* [PrizePresentation](ThinTrees/PrizePresentation.lean) uses the endpoint
  order read from the input and finite rational filters. [PrizeProgram](ThinTrees/PrizeProgram.lean)
  supplies the exact rows, bins, objective bound and radius.
  [Oracles.binary_halving](ThinTrees/HalfTime.lean) charges the binary
  length of an arbitrary guess Λ. [NumericalTrace](ThinTrees/PrizeNumerical.lean)
  follows the adaptive sign decisions and terminal SDP outputs through
  the doubling search.
* [PrizeSolverWork](ThinTrees/PrizeSolverWork.lean) gives an additional
  conditional bound for the numerical solver work. It uses the initial
  volume ratio, progress between consecutive centers, and the query
  count of the integer minimizer on each bin. [NumericalWork](ThinTrees/NumericalWork.lean)
  adds these charges to an arbitrary signed query and sums them over
  the marginal transcript, including repeated objectives.
  [NumericalFamily](ThinTrees/NumericalFamily.lean) fixes the plans,
  charges and rate polynomials before the input is chosen. It derives
  the charge for each instance from the local solver contracts.
* [CostTimeExecution](ThinTrees/CostTimeExecution.lean) follows the first
  product at `x`, the capped primal-dual LP, the second product at the
  optimum and the adaptive independence queries. [MarginalTimeReduction](ThinTrees/MarginalTimeReduction.lean)
  bounds the master queries and the basic distribution, including
  its rational encoding. The support bound also covers one vertex.

## Assumptions and differences from the manuscript

* The manuscript deduces the signing estimate with constant 40 for
  rational outer products from Ezeunala–Jiang's bound of 13. Lean proves
  the estimate at 40 using the verified OpenAI algorithm. The names
  `EJ` and `RankOneSigning` denote intermediate specifications at 40.
  [SigningChoice](ThinTrees/SigningChoice.lean) is a separate logical
  equivalence. The machine bound uses the timed simulation above.
* Theorem 1.4 uses the zero-cost case of OpenAI’s Corollary 7.1.
  The pinned OpenAI sources prove the [algorithmic strong thin tree theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Combinatorics/ThinTrees/Encoding/AlgorithmicMain.lean).
  [StrongMachine](ThinTrees/StrongMachine.lean) encodes the multigraph,
  runs that machine with its polynomial clock and decodes the edge labels.
  [CutPacking](ThinTrees/CutPacking.lean) proves the fractional reduction.
  It discards loops and makes `min(2m², ⌊4m x_e⌋)` copies of each other
  edge. For `m > 0` each nontrivial cut has at least `2m` copies. With zero costs,
  one call gives a supported tree with thinness `2C`, where `C` is the
  upstream constant. The empty edge list is handled separately by the
  cut condition. This proof uses no face-rounding result.
* The [graphic partition](ThinTrees/Partition.lean) implementation
  uses rank minimization and transfers to construct a maximum family
  of forests on explicit copies. [IntegerSFM](ThinTrees/IntegerSFM.lean)
  uses greedy chains for the Lovász extension and a rational ellipsoid.
  The manuscript calls Terao, Theorem 14, and Iwata–Fleischer–Fujishige,
  Theorem 3.7, as black boxes. Lean proves the needed guarantees by
  these alternative implementations. The surrounding reductions and
  the explicit-copy representation follow the manuscript.
* The terminal deletion program uses the grounded semidefinite program,
  rational center and relative interior estimates from the manuscript.
  [TerminalSolver](ThinTrees/TerminalSolver.lean) proves the specialized
  de Klerk–Vallentin guarantee by running the rational ellipsoid directly.
  [TerminalRational](ThinTrees/TerminalRational.lean) also proves an
  existence result by density. The numerical procedure uses the finite
  search in [TerminalOptimize](ThinTrees/TerminalOptimize.lean).
* [FormDerivative](ThinTrees/FormDerivative.lean) derives the exponential
  derivative by differentiating a product of exponentials. The proof
  uses the same integral identity in the matrix estimate.
* Some scalar bounds are looser, including 2 for the sum of inverse
  squares. The real limit proofs use a common
  [rational projection](ThinTrees/Density.lean) fixing 1.

## Solver libraries and reductions

| Operation | Library result and local proof |
|---|---|
| Minimum cut | [CSLib Frontier's Edmonds–Karp](https://github.com/cslib-community/cslib-frontier/blob/5e816ba8342765c4069008e6625e332419e23779/CslibFrontier/Algorithms/Lean/MaxFlow/EdmondsKarp.lean) is applied after [aggregating parallel arcs](ThinTrees/EdmondsKarp.lean). [EdmondsKarpRAM](ThinTrees/EdmondsKarpRAM.lean) checks the word width and the cut returned by the uniform Word-RAM implementation, including ties. |
| Rational linear programming | [OpenAI's strongly polynomial LP proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Optimization/LinearProgramming/Optimization.lean) supplies a rational RAM machine. [OAIDense](ThinTrees/OAIDense.lean) adapts its indexing and precision bounds. [DensePrice](ThinTrees/DensePrice.lean) extracts both the primal solution and cap prices. |
| Basic solutions | [DenseBasic](ThinTrees/DenseBasic.lean) preserves tight rows while optimizing one coordinate at a time. [DenseDemand](ThinTrees/DenseDemand.lean) and [DenseMarginal](ThinTrees/DenseMarginal.lean) apply it to deletion and marginal LPs. |
| Exact marginals | [SmallBall](ThinTrees/SmallBall.lean) and [GLS](ThinTrees/GLS.lean) turn a small feasible witness into a margin for the adaptive master. [CheckedEllipsoid](ThinTrees/CheckedEllipsoid.lean) supplies its stopping rule. |
| Integer submodular minimization | [Lovasz](ThinTrees/Lovasz.lean) and [IntegerSFM](ThinTrees/IntegerSFM.lean) apply the [rational ellipsoid covering theorem](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/SmoothedSDP/EllipsoidCover.lean). [EntropySFM](ThinTrees/EntropySFM.lean) bounds the range using the empty set, full set and singletons. |
| Threshold separation | [ThresholdRatValue](ThinTrees/ThresholdRatValue.lean) evaluates the explicit inequalities over the rationals. [ThresholdScan](ThinTrees/ThresholdScan.lean) checks these before [entropy separation](ThinTrees/ThresholdEntropy.lean). [ThresholdController](ThinTrees/ThresholdController.lean) proves feasibility or excludes a ball. |
| Terminal deletion | [TerminalOracle](ThinTrees/TerminalOracle.lean) tests scalar constraints and the grounded matrix. [TerminalBall](ThinTrees/TerminalBall.lean) proves a quantitative near-optimal ball. [TerminalSize](ThinTrees/TerminalSize.lean) bounds center counts and rational widths. [LibrarySize](ThinTrees/LibrarySize.lean) bounds the actual terminal answers in a prize transcript. |

## Multitape machine bounds

[Runtime.RunsInPolyTime](ThinTrees/RuntimeBounds.lean) uses CSLib Frontier's
`Turing.MultiTapeTM.ComputableInTimeAndSpace`. One deterministic machine
has both time and space bounded by `c * (N + 2)^d` for fixed natural
numbers `c,d`, where `N` is the length of its encoded input. The lemma
`runs_iff` proves equivalence to `ComputableInPolyTime`. Machine existence
is a proof in Lean. The project does not extract or benchmark a native
rounding executable.

For this statement [RuntimeGraph](ThinTrees/RuntimeGraph.lean) stores
the vertex count and the ordered list of pairs of endpoints in binary.
Rational vectors use `encList encRat`. A subset of the edges is an
`encBits` mask in input order. Sizes used as unary counters inside a
machine are computed from the encoded inputs or supplied as explicit
parameters of the stated subproblem. The time bound covers all values
of the encoding's domain. Correctness applies to the feasible graph
inputs in the respective theorem. The earlier `BinaryInput` format is
used by the separate query-count proof.

[from_face_machine](VerifiedLibraries.lean) builds the signed-cost and
marginal machines from any verified deterministic face routine.
The separate [algorithms_with_machine_bounds](VerifiedLibraries.lean)
records the earlier reference algorithms and their query bounds.
[Machines](ThinTrees/RuntimeAlgorithms.lean) collects the uniform bounds
for the same LP solver, flow program and signing function. The
`QueryRuns` and `Linked` fields identify the reference algorithms.
The multitape proof uses the rank-preserving transfer implementation of
packing. The earlier query result
`algorithms_with_libraries` selects the optional partition solver.
Both work on explicit edge copies.

| Stage | Machine result and input boundary |
|---|---|
| LP and flow | [RuntimeLP](ThinTrees/RuntimeLP.lean) simulates the rational RAM and reads the primal and dual answer. [RuntimeBasic](ThinTrees/RuntimeBasic.lean) computes basic solutions. [RuntimeCut](ThinTrees/RuntimeCut.lean) obtains minimum-cut masks, including the chosen side of a tie. |
| Minimal face | [RuntimeProduct](ThinTrees/RuntimeProduct.lean) splits at tight sets. [RuntimeIndependence](ThinTrees/RuntimeIndependence.lean) tests independence. [RuntimePriceData](ThinTrees/RuntimePriceData.lean) computes the capped optimum and cap prices on the blocks. |
| Packing | [RuntimeLayout](ThinTrees/RuntimeLayout.lean) generates all copies from the graph and point and bounds the count by `2*m*n` for `n+1` vertices. [RuntimeInitial](ThinTrees/RuntimeInitial.lean) constructs an initial packing. [RuntimeRepackSigning](ThinTrees/RuntimeRepackSigning.lean) signs and repacks from a joint request. |
| Face refinements | [RuntimeDeletionBins](ThinTrees/RuntimeDeletionBins.lean) computes prices and active dyadic scales from a supplied rational panel. [RuntimeDeletionMetricTime](ThinTrees/RuntimeDeletionMetricTime.lean) processes a panel with explicit selected demands. [RuntimeDeletionJudge](ThinTrees/RuntimeDeletionJudge.lean) includes the guarded separation from a quotient and matched record pairs. |
| Adaptive signing | [RuntimeSigningQuery](ThinTrees/RuntimeSigningQuery.lean) constructs rational outer products from radical data. [RuntimeSigningTrace](ThinTrees/RuntimeSigningTrace.lean) accounts for the calls including rejected proposals. |
| Numerical computations | [RuntimeEllipsoidSFM](ThinTrees/RuntimeEllipsoidSFM.lean) minimizes integer submodular functions with a value machine. [RuntimeEntropyDynamic](ThinTrees/RuntimeEntropyDynamic.lean) computes the actual midpoint estimate from one row description for all free and fixed masks. [RuntimeTerminalSolution](ThinTrees/RuntimeTerminalSolution.lean) proves weak optimization from explicit SDP data. [RuntimeEntropyRetained](ThinTrees/RuntimeEntropyRetained.lean) implements the terminal keep rule. |
| Prize search | [RuntimePrizeWalk](ThinTrees/RuntimePrizeWalk.lean), [RuntimePrizeSearch](ThinTrees/RuntimePrizeSearch.lean) and [RuntimePrizeLevels](ThinTrees/RuntimePrizeLevels.lean) cover the walk, grid, guessing, fallback and dyadic levels. The machine evaluates all guesses and returns the same first passing answer as the short-circuit plan. |
| Halving | [ExecGrid](ThinTrees/ExecGrid.lean) and [ExecForm](ThinTrees/ExecForm.lean) construct the numerical input. [ExecTemplate](ThinTrees/ExecTemplate.lean) and [ExecTerminal](ThinTrees/ExecTerminal.lean) generate the inequalities with explicit coordinate and pivot orders. [ExecIncrement](ThinTrees/ExecIncrement.lean) proves that the machine returns the mask from the sign plan. |
| Value approximation | [ExecOpt](ThinTrees/ExecOpt.lean) computes the value at any partial assignment. The tolerance is binary. Only the reciprocal of the program accuracy needs a unary allowance. |
| Signed costs and marginals | [RuntimeReduction](ThinTrees/RuntimeReduction.lean) reduces the signed problem to the two component machines. [RuntimeMarginal](ThinTrees/RuntimeMarginal.lean) processes each adaptive objective and returns rational weights and tree masks with the prescribed marginals given a signed machine. |

### From one packing to the next

[ExecSitesLoop](ThinTrees/ExecSitesLoop.lean) implements the restart
loop. [ExecAttempt](ThinTrees/ExecAttempt.lean) constructs the whole
history including [Taylor sums](ThinTrees/ExecTaylorValid.lean), normalized
[panels](ThinTrees/ExecPanel.lean), the [nonmetric case](ThinTrees/ExecTriangle.lean)
and the [metric case](ThinTrees/ExecFaceMetric.lean). The
[density test](ThinTrees/ExecSitesDense.lean) generates integer networks
for forced pairs. [ExecSites](ThinTrees/ExecSites.lean) proves that a
split increases the site count and that the final pruning is correct.
[ExecSigning](ThinTrees/ExecSigning.lean) signs both blocks jointly and
repacks the positive side. [ExecOuterController](ThinTrees/ExecOuterController.lean)
uses the size tests and the saved first tree. The asymptotic threshold
does not occur in the machine input.

### Oracle time and precision

[ExecOracle.Costed](ThinTrees/ExecOracleCost.lean) specifies two deterministic
multitape machines. One produces the next query or final output and one
records a reply. On every oracle, a single polynomial bounds the total
of all their clocks, every transmitted mask and the one-bit replies,
including the final output computation. [CutPrize.input_length](ThinTrees/CutPrize.lean)
gives the exact dependence on the binary graph, rational vectors,
rational accuracy and unary `⌈1/η⌉` allowance. On the graphic application
the oracle itself is computed in polynomial time. The signed and marginal
results use ordinary multitape machines without an oracle.

[ExecAdaptive.Costed](ThinTrees/ExecAdaptiveCost.lean) charges each sign choice,
the terminal step and their data transfers. The move supplier is external
in Lemma 3.1. For Theorem 1.4, [ExecGeneral](ThinTrees/ExecGeneral.lean) includes
the computation of moves. The guess Λ is binary and `⌈1/ε⌉` is unary.
The separate additive tolerance ν of Lemma 3.6 needs just
`Nat.clog 2 ⌈1/ν⌉` precision bits. The auxiliary
[work ledger](ThinTrees/LibraryControllers.lean) has its own accounting
hypothesis, which is absent from all these machine theorems.
