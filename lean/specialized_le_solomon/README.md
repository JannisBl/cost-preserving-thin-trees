# The light-spanner estimate used in Lemma 3.3

[Main.lean](Main.lean) proves `ThinTrees.LS.lightSpanner : ThinTrees.LightSpanner`.
The [statement](../ThinTrees/LightSpanner.lean) is the one used by the
root estimate in the manuscript.
The mathematical proof is independent of the signing and machine libraries.
[SourceOracle.lean](SourceOracle.lean) proves the separate runtime claim
for the sparse oracle.

## Scope

We specialize Le and Solomon, [*A unified framework for light spanners*,
Definition 1.9 and Theorem 1.10(2)](https://arxiv.org/pdf/2008.10582#page=11),
to stretch close to one and an oracle that keeps every distinct source edge.
The input is a finite simple positively weighted graph with a connected
spanning subgraph $B$. Write $W=w(B)$. The constants are uniform over
graphs, weights, scales and the choice of $B$.

For $\chi\ge 1$, $\zeta>0$ and $D\zeta<1/2$, the local condition
`Network.Sources` bounds the weight of any set of edges in $[L,2L)$
whose endpoints are covered by $r$ sets of full-graph diameter at most
$D\zeta L$. The bound is $\chi rL$. The sets may overlap.
[Road.sources](../ThinTrees/LightLifting.lean) proves this condition for
the manuscript's graph using [Feasible.sparse_oracle](../ThinTrees/Root.lean).

The resulting subgraph has routes of length at most $(1+D\zeta)w(e)$
for every original edge $e$, and has weight at most

$$
D(\chi/\zeta+1/\zeta^2)\log(2/\zeta)\, W.
$$

[Assembly.lean](Assembly.lean) chooses the exponent $d=1$. A spanning
path suffices for the application. There is no need to compute an MST.

## Proof guide

The proof follows the multiscale potential argument in Sections 6, 10
and [12](https://arxiv.org/pdf/2008.10582#page=70). It uses the greedy
redundancy test from Section 12.2, equation (65), and charges the two
kinds of edges separately. The implementation of the clustering argument
differs from Lemma 12.1. Returning all source edges allows one global
greedy pass and a bound on all disjoint families of contractions. This
replaces the five-step partition and orientation in the general proof.

1. **Greedy selection.** [Greedy](Greedy.lean) starts with $B$ and
   processes edges in increasing weight order with a fixed tie break.
   Keep an edge if there is no route of length at most $(1+\zeta)w(e)$.
   A distance test just before insertion certifies a gap of at least
   $(1+\zeta/2)w(e)$. [Basic](Basic.lean) specifies the distance and
   per-bin inequalities. [Profiles](Profiles.lean) records these tests
   together with the full-graph Lipschitz functions. [Initial](Initial.lean)
   interpolates along the edges of $B$, giving arbitrarily fine connected
   covers of total mass at most $W$.
2. **Potential.** [Interface](Interface.lean) defines $\Phi(L)$ as the
   infimum of the total mass of covers connected by intersections. Each
   set has diameter bounded by its mass in $[4096L,16384L]$.
   [Parts](Parts.lean), [Balance](Balance.lean) and [Potential](Potential.lean)
   prove $0\le\Phi(L)\le W+4096L$. For a finer cover of mass $w$, every
   disjoint family of contractions to diameters at most $4096L$ saves
   at most $M=w-\Phi(L)+4096L$. This works without an attained infimum.
3. **Clustering at one scale.** For the bin $[L,2L)$ choose
   $R=2^q$ between $262144/\zeta$ and $524288/\zeta$ and set
   $\mu=4096L/R$. The old masses lie in $[\mu,4\mu]$.
   [Coarse](Coarse.lean) and [Transfer](Transfer.lean) group old sets
   into connected tiles. [Halo](Halo.lean) extracts disjoint groups
   saving at least $L$ each and bounds the mass in their vicinity.
   [Degree](Degree.lean) and [Residual](Residual.lean) show that a tile
   with three remaining close neighbors would permit another such saving.
   Every selected edge therefore lies in the exceptional region of mass
   at most $10^6(M+L)$ or in a neighborhood of at most three touching tiles.
4. **Weight at one scale.** The source bound controls the exceptional
   region. For a connected collection of old sets of mass $m$ containing
   both ends of each selected edge in $F$, [Local](Local.lean) proves a
   diameter bound $m-\Delta$ with $|F|\mu^2\le 2m\Delta$.
   [LocalPath](LocalPath.lean) constructs a chain between two points.
   [LocalEdges](LocalEdges.lean), [LocalCount](LocalCount.lean) and
   [LocalSavings](LocalSavings.lean) use the greedy gaps to separate
   shortcut savings along the chain. [Packing](Packing.lean) and
   [Payment](Payment.lean) bound the cost of overlapping neighborhoods
   by comparing with disjoint ones. [Step](Step.lean) takes the infimum
   over the old cover and obtains the bin weight bound

   $$
   10^{10}\bigl(\chi L/\mu+(L/\mu)^2\bigr)
   \bigl(\Phi(L/R)-\Phi(L)+4097L\bigr).
   $$

5. **Summation.** [Scales](Scales.lean) telescopes the potential
   differences with a shift of $q$ dyadic bins. The widths sum to at
   most $4W$ and at most $q$ positive boundary terms remain. This gives
   one logarithm in $2/\zeta$, independent of the smallest edge weight.
   [Assembly](Assembly.lean) includes the base edges in the answer and
   handles an empty base separately. [Step](Step.lean) proves both
   intermediate estimates in `ScaleProof`, which [Main](Main.lean)
   supplies to `of_scale`.

## Runtime and verification

The [root proof](../ThinTrees/Light.lean) uses the spanner to bound
the total weight of essential chords. Subdivision, cover selection and
spanner construction are existence arguments. They contribute no calls
to the [rounding machine](../VerifiedLibraries.lean).

`LS.sourceOracle` uses a binary list of source edge indices in the
supplied graph. A single deterministic multitape machine removes
duplicates using [CSLib Frontier's list algorithm](https://github.com/cslib-community/cslib-frontier/blob/5e816ba8342765c4069008e6625e332419e23779/CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/EraseDupsBy.lean).
Its time and space are polynomial in the encoded query length. The
specification proves equality of the decoded output with the source
set, a one-edge route for every source, and the weight bound above.

From the Lean project root, run `lake build specialized_le_solomon.Main` for the
mathematical theorem. Run [`./verify.sh`](../verify.sh) for the oracle,
the linked manuscript and machine proofs, and the dependency and axiom
checks. The [project README](../README.md) describes the build environment.

To replay just these two results and their transitive dependencies in
a fresh Lean kernel after building, run the following from the Lean project root.
The temporary export is removed on exit.

```sh
(
  set -e
  proof=$(mktemp)
  trap 'rm -f "$proof"' EXIT
  lake env leanexport specialized_le_solomon.Main specialized_le_solomon.SourceOracle \
    -- ThinTrees.LS.lightSpanner ThinTrees.LS.sourceOracle > "$proof"
  lake env leanchecker-paranoid --from-export "$proof"
)
```
