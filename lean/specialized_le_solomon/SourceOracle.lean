module

public import ThinTrees.LightLifting
public import ThinTrees.RuntimeBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

/-! # The sparse oracle in the proof of Lemma 3.3

The query gives a list of source edge indices in the supplied graph.
Their order and multiplicity are immaterial. The same deterministic
machine works for every graph and every injective numbering of its edges.
The size bound here is in the encoded query length. The rounding algorithm
never constructs the auxiliary subdivided graph.
-/
namespace ThinTrees.LS
open Chords Chords.Data Finset Turing.MultiTapeTM

def answer {V E : Type} (G : Light.Network V E) (number : E → ℕ)
    (ids : List ℕ) : Finset E :=
  G.edges.filter fun e => number e ∈ ids

/-- The returned indices are distinct and select exactly the source
edges. Each source has a one-edge route and the output has the claimed
total weight, including any path segments in the query. -/
def SourceSpec {V E : Type} (G : Light.Network V E) (δ χ : ℝ)
    (run : List ℕ → List ℕ) : Prop :=
  ∀ (number : E → ℕ), Set.InjOn number ↑G.edges →
    ∀ L : ℝ, 0 < L → ∀ r : ℕ, 1 ≤ r → ∀ C : Fin r → Set V,
    (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, ∃ s, G.Route G.edges u v s ∧ s ≤ δ * L) →
    ∀ F ⊆ G.edges, (∀ e ∈ F, L ≤ G.weight e ∧ G.weight e < 2*L) →
    (∀ e ∈ F, (∃ i, G.src e ∈ C i) ∧ (∃ j, G.dst e ∈ C j)) →
    ∀ ids : List ℕ, ids.toFinset = F.image number →
    let A := answer G number (run ids)
    (run ids).Nodup ∧ (run ids).toFinset = F.image number ∧ A = F ∧
      (∑ e ∈ A, G.weight e) ≤ χ * r * L ∧
      ∀ e ∈ F, G.Route A (G.src e) (G.dst e) (G.weight e)

theorem source_spec {V E : Type} {G : Light.Network V E} {δ χ : ℝ}
    (h : G.Sources δ χ) : SourceSpec G δ χ List.dedup := by
  intro number inj L hL r hr C hd F hf hw he ids hi
  have ha : answer G number ids.dedup = F := by
    ext e
    unfold answer
    rw [mem_filter, List.mem_dedup, ← List.mem_toFinset, hi, mem_image]
    exact ⟨fun ⟨hg,f,hf',eq⟩ => inj (hf hf') hg eq ▸ hf',
      fun h' => ⟨hf h',e,h',rfl⟩⟩
  refine ⟨List.nodup_dedup _, List.toFinset_dedup.trans hi, ha, ?_, ?_⟩
  · rw [ha]
    exact h L hL r hr C hd F hf hw he
  · intro e hmem
    rw [ha]
    simpa using Light.Network.Route.cons hmem
      (show G.joins e (G.src e) (G.dst e) from Or.inl ⟨rfl,rfl⟩) (.nil (G.dst e))

theorem sourceOracle :
    ∃ run : List ℕ → List ℕ, Runtime.RunsInPolyTime (encList encNat) (encList encNat) run ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
        {x : Data V E} {ord : Order V} {ξ δ : ℝ} (P : Road x ord ξ) {p : E → ℝ},
        x.Feasible → x.Kernels p → δ ≤ x.β / 2 → δ < 1/2 →
        SourceSpec P.net δ (4 * density x.ε + 2) run := by
  refine ⟨List.dedup,Runtime.runs_iff.mpr ?_,?_⟩
  · exact (ComputableInPolyTime.id' (encIn := encList encNat)).dedup
  · intro V E _ _ _ x ord ξ δ P p hx hk hδ hsmall
    exact source_spec (P.sources (hx.sparse_oracle hk (consecutive ord) hδ hsmall))

end ThinTrees.LS
