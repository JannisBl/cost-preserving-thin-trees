# Cost-preserving globally thin spanning trees and exact edge marginals

[**Statements.lean**](Statements.lean) contains the 13 proved results of the
paper in manuscript order. Each declaration gives its statement and a short
proof that invokes the corresponding development. All 13 are in the namespace
`ThinTrees.Paper`. No auxiliary definitions or results are declared in that file.

For a point in the spanning tree polytope and any signed cost vector,
Theorem 1.1 gives a tree in the point's minimal face. The tree satisfies
all cut bounds simultaneously and does not increase the cost. Corollary 1.2
uses the same thinness constant for a distribution with the prescribed edge
marginals. For rational inputs the formalization includes deterministic
polynomial time on multitape Turing machines.

## Manuscript results

The links in the third column open the declarations. The last column points
to definitions and proofs that explain the notation used in each statement.

| Paper | TeX label | Declaration in `Statements.lean` | What to inspect |
|---|---|---|---|
| Theorem 1.1 | `thm:cost` | [`cost_preserving`](Statements.lean#L12) | [Faces, cuts and costs](ThinTrees/Statement.lean) and [signed rounding](ThinTrees/RuntimeMarginal.lean#L73) |
| Corollary 1.2 | `cor:marginals` | [`exact_marginals`](Statements.lean#L25) | [Support and exact weights](ThinTrees/Rational.lean#L24) and [rational output](ThinTrees/RuntimeMarginal.lean#L77) |
| Theorem 1.3 | `thm:face` | [`face_preserving`](Statements.lean#L39) | [Tree in the minimal face](ThinTrees/RuntimeReduction.lean#L24) |
| Theorem 1.4 | `thm:prize` | [`prize_preserving`](Statements.lean#L47) | [Unit cut bounds](ThinTrees/CutPacking.lean#L16), [matroid prize guarantee](ThinTrees/CutPrize.lean#L112) and [oracle runtime](ThinTrees/ExecOracleCost.lean#L31) |
| Lemma 2.1 | `lem:form` | [`auxiliary_form`](Statements.lean#L61) | [Packing and matrix](ThinTrees/ExecAuxiliaryAverage.lean#L94) and [all choices of quotient trees](ThinTrees/ExecAuxiliaryAverage.lean#L58) |
| Lemma 2.2 | `lem:frame` | [`frame`](Statements.lean#L68) | [Frame, rank and precision](ThinTrees/ExecFrame.lean#L95) |
| Lemma 2.3 | `lem:marked` | [`marked_edges`](Statements.lean#L74) | [Marked-edge bound](ThinTrees/ExecMarked.lean#L25) and [prescribed split](ThinTrees/ExecMarkedSplit.lean#L60) |
| Lemma 3.1 | `lem:half` | [`halving`](Statements.lean#L81) | [Real inputs](ThinTrees/Halving.lean#L25), [rational algorithm](ThinTrees/ExecAdaptive.lean#L20) and [common cutoff](ThinTrees/ExecAdaptiveLibrary.lean#L27) |
| Lemma 3.2 | `lem:midpoint` | [`midpoint`](Statements.lean#L89) | [Terminal upper bound](ThinTrees/MidpointDeletion.lean#L46) and [midpoint inequality](ThinTrees/MidpointAverage.lean#L181) |
| Lemma 3.3 | `lem:root` | [`root_bound`](Statements.lean#L102) | [Value at the empty assignment](ThinTrees.lean#L85) |
| Lemma 3.4 | `lem:essential` | [`essential_chords`](Statements.lean#L110) | [Lower bound on alternate walks](ThinTrees/Essential.lean#L236) |
| Lemma 3.5 | `lem:clusters` | [`cluster_bound`](Statements.lean#L117) | [Chord count for a cluster cover](ThinTrees/Clusters.lean#L102) |
| Lemma 3.6 | `lem:opt` | [`approximate_value`](Statements.lean#L129) | [Additive accuracy and precision bits](ThinTrees/ExecOptLibrary.lean#L37) |

## Build and check

Install [elan](https://github.com/leanprover/elan) and Git. The
[toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json)
are pinned. The first run downloads these dependencies. From the
directory containing [lakefile.lean](lakefile.lean), run

```sh
lake exe cache get
lake build
```

The first command downloads the Mathlib build cache. The second builds
[`Solution`](Solution.lean) and all the proofs it imports. Lake prepares
the [external proof dependencies](Vendor/README.md) automatically. The
first build compiles substantial linear programming and signing libraries.

Run [`./verify.sh`](verify.sh) with Bash and Python 3.9 or newer for the
full project audit. It also runs `lake build`, so it can replace the second
command above.

To read the proofs in VS Code, open this directory with the Lean 4 extension.
In [Statements.lean](Statements.lean), use Go to Definition on a result in a
proof or on a predicate such as `ExecFrame.Specification` in a statement.

### Palomar and Comparator

The Lean project path relative to the repository root is `lean`.
[`formalization.yaml`](formalization.yaml) describes the scope and sources.
[`comparator.json`](comparator.json) selects the four Section 1 results.
[`Challenge.lean`](Challenge.lean) states them independently using Mathlib
and CSLib. Each statement ends in a deliberate `sorry`. The solution
re-exports the fully proved declarations from [`Statements.lean`](Statements.lean).

Run the following command from `lean/` in a **separate clean checkout**
before any other Lake command creates a `.lake` directory there. On Linux
Comparator needs an unprivileged user and a working `bubblewrap` installation.

```sh
lake comparator --config comparator.json
```

Comparator checks the formal statements against the proofs. A reader can
compare the definitions and the four statements with Section 1 of the
[manuscript](../manuscript/main.pdf).

<details>
<summary>Linux troubleshooting for Lean 4.38.0-rc1</summary>

If Bubblewrap reports `Unknown option --cap-drop ALL`, this version of
Lake has passed the option and its argument as a single string. The
following Bash command separates them and preserves the sandbox settings.
Run it in the clean checkout.

```bash
(
  set -eu
  wrapper=$(mktemp "$PWD/.bwrap.XXXXXXXX")
  trap 'rm -f "$wrapper"' EXIT
  cat > "$wrapper" <<'EOF'
#!/usr/bin/env bash
set -eu
args=()
for arg in "$@"; do
  if [[ "$arg" == "--cap-drop ALL" ]]; then
    args+=(--cap-drop ALL)
  else
    args+=("$arg")
  fi
done
exec bwrap "${args[@]}"
EOF
  chmod +x "$wrapper"
  COMPARATOR_BWRAP="$wrapper" lake comparator --config comparator.json
)
```

</details>

## What is checked

* [CheckStrategy.lean](CheckStrategy.lean) checks the list of 13 declarations
  and follows their dependencies through Lean proof bodies. It checks that
  Theorem 1.4 uses OpenAI’s strong thin tree algorithm and is independent
  of the face routine in Theorem 1.3. When the paper is
  present at `../manuscript/main.tex`, it also checks the TeX labels in order.
  The Lean project can be checked separately using its embedded index.
* [CheckAll.lean](CheckAll.lean) checks the axioms of the local development,
  the imported OpenAI signing and thin tree modules and the named results in
  [Audit.lean](Audit.lean). The allowed axioms are `propext`,
  `Classical.choice` and `Quot.sound`. Run `lake env lean Audit.lean` to
  print individual reports. Matching the mathematical meaning of the
  statements to the prose requires human review.

## Scope of the formalization

[The joint result](VerifiedLibraries.lean#L156) covers the signed-cost and
marginal algorithms. [Theorem 1.4](ThinTrees/CutPrize.lean#L199) takes one
point in the independence polytope with mass at least one on every nontrivial cut.
Its reference tree comes from the [zero-cost rounding proof](ThinTrees/CutPrize.lean#L123).
Theorem 1.3 uses the [verified signing algorithm](ThinTrees/KSVerified.lean)
with constant 40 for rational outer products. The [specialized Le–Solomon
estimate](specialized_le_solomon/README.md) is proved locally. No external
theorem hypotheses remain.

Theorem 1.4 uses the manuscript's independence oracle and charges the reciprocal
accuracy in unary. Lemma 3.1 takes the moves as input. The general prize
algorithm computes them. The face, signed-cost and exact-marginal algorithms
use ordinary deterministic machines. The formalization proves the existence
and correctness of those machines and bounds their time on binary inputs.

The [proof guide](ProofGuide.md) gives a [map of the proofs](ProofGuide.md#proof-map),
[implementation differences](ProofGuide.md#assumptions-and-differences-from-the-manuscript)
and [machine bounds](ProofGuide.md#multitape-machine-bounds).
