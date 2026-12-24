module

public import ThinTrees.SiteForestTransfer
public import ThinTrees.ForestCopies

@[expose] public section

/-! Maximum partition for arbitrary multiplicities. The target is an
upper bound by splitting each forest inside and outside the test set.
A transfer consumes one available copy while preserving that target. -/

namespace ThinTrees.PackingAlgorithm.Partial
open MoveSearch Finset UnionRank

variable {n m b R C q : ℕ} {G : Graph (n+1) m} {c : Fin m → ℕ}

theorem forests_upper {V : Family m b} (hv : Forests G c V) :
    AtLeast G.trees (empty m b) c (∑ i, (V i).card) := by
  intro S
  have ho : (∑ i, (V i \ S).card) ≤ outside c S := by
    have he (i : Fin b) : (V i \ S).card = ∑ e, if e ∈ S then 0 else mark (V i) e := by
      calc
        _ = ∑ e, mark (V i \ S) e := by rw [sum_mark,inter_univ]
        _ = _ := sum_congr rfl fun e _ => by by_cases h : e ∈ S <;> simp [mark,h]
    simp_rw [he]
    rw [sum_comm]
    apply sum_le_sum
    intro e _
    by_cases h : e ∈ S
    · simp [h]
    simpa [h] using hv.2 e
  refine (le_trans ?_ (Nat.add_le_add (le_refl (total G.trees (empty m b) S)) ho))
  unfold total
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨T,ht,hsub⟩ := hv.1 i
  rw [← card_inter_add_card_sdiff (V i) S,empty,empty_union]
  exact Nat.add_le_add_right ((card_le_card (inter_subset_inter hsub (Subset.refl S))).trans
    (baseRank_le ht S)) _

theorem transfer_optimal (o : Optimizer m R C q) (hg : G.trees.Nonempty) (hb : b ≤ R)
    (hb' : 0 < b) (hc : ∀ i, c i ≤ C) :
    let W := Copies.allocate c (byTransfer o G b c).1
    Copies.Packed G W ∧ ∀ D : Copies.Parts c b, Copies.Packed G D →
      ∑ i, (D i).card ≤ ∑ i, (W i).card := by
  let z := target o G (empty m b) c
  have ht : AtLeast G.trees (empty m b) c z := (target_iff o hg hb hc).mp le_rfl
  obtain ⟨hr,hu,_⟩ := fill_spec o hg hb hb' _ hc le_rfl ht
  let U := (fill o G z (∑ i,c i) (empty m b) c).1
  let V : Family m b := fun i => PackingAlgorithm.extract G (U i)
  have hv : Forests G c V := by
    refine ⟨fun i => (forest_oracle hg _).mp
      (CostLP.acyclic_iff.mpr (extract_sub G (U i)).2),fun e => ?_⟩
    have hle : (∑ i, mark (U i) e) ≤ c e := by simpa [empty,mark] using hu e
    refine le_trans (sum_le_sum fun i _ => ?_) hle
    by_cases h : e ∈ V i
    · exact le_of_eq (by simp [mark,h,(extract_sub G (U i)).1 h])
    simp [mark,h]
  have hz : z ≤ ∑ i, (V i).card := by simpa only [V,extract_rank hg] using hr
  obtain ⟨hw,hproj⟩ := Copies.allocate_spec hv
  refine ⟨hw,(Copies.maximum_iff hg hw).mpr ?_⟩
  rw [hproj]
  exact fun D hd => ((target_iff o hg hb hc).mpr (forests_upper hd)).trans hz

end ThinTrees.PackingAlgorithm.Partial
