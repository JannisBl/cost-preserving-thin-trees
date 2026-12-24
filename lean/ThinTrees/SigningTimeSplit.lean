module

public import ThinTrees.SigningTimeLeaf

@[expose] public section

/-! # Following the exact triple-split recursion with the original bags

Every split uses the same terminal test, numbering and rational
restriction as CutRoutine.build. All quotient leaves retain their
multiplicities. The recursive counter counts every minimum cut.
-/

noncomputable section
namespace ThinTrees.Site
open Marginal Decomposition Finset CostLP

variable {n m d t : ℕ} {G : Graph (n+1) m} {H : Graph d m}
  {B : Bags n d} {z : QVector m}

def mergeSites {Y : Finset (Fin d)} (h : Source t G B H (real z)) (D : Decomposition.Split Y)
    (hy : Tight H (real z) Y)
    (l : Numbered t G (B.left D) (quotient H D.left) (real (restrict (H.inside Y) z)))
    (r : Numbered t G (B.right D) (quotient H D.right) (real (restrict (H.inside Y)ᶜ z))) :
    Numbered t G B H (real z) := by
  have desc : SpanningPolytopeDescription := rank_of_packing treePacking
  let L := l.family
  let R := r.family
  let := L.fin
  let := R.fin
  let P := Sum.elim L.P R.P
  have hd := hy.2.1
  have hy' := hy.1
  refine ⟨⟨L.Q ⊕ R.Q,inferInstance,P,?_,?_,?_,?_,?_⟩,l.count+r.count,
    finSumFinEquiv.symm.trans (Equiv.sumCongr l.index r.index)⟩
  · rintro (i|i)
    · exact L.valid i
    exact R.valid i
  · intro _
    rw [Fintype.sum_sum_type]
    change (∑ i, (L.P i).rank) + (∑ i, (R.P i).rank) = d-1
    rw [L.rank, R.rank,card_compl,Fintype.card_fin]
    omega
  · intro _ f
    rw [Fintype.sum_sum_type]
    change (∑ i, (L.P i).balance f) + (∑ i, (R.P i).balance f) = B.balance f
    rw [L.balance, R.balance]
    exact B.split_balance D f
  · intro _ w hw
    rw [Fintype.sum_sum_type]
    refine (add_le_add (L.load w hw) (R.load w hw)).trans ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    by_cases he : e ∈ H.inside Y <;> simp [restrict_real,mask,he]
  intro _ U hU
  obtain ⟨A,ha,hwa⟩ := L.glue (fun i ↦ U (.inl i)) (fun i ↦ hU (.inl i))
  obtain ⟨C,hc,hwc⟩ := R.glue (fun i ↦ U (.inr i)) (fun i ↦ hU (.inr i))
  rw [restrict_real] at ha hc
  have hsa := mask_supported ha (h.left desc D hy).poly
  have hsc := mask_supported hc (h.right desc D hy).poly
  have hdis : Disjoint A C := disjoint_left.mpr fun _ he he' ↦ mem_compl.mp (hsc he') (hsa he)
  refine ⟨A ∪ C,D.glue desc (by omega) (by omega) ha hc hsa hsc,fun w hw ↦ ?_⟩
  rw [sum_union hdis,Fintype.sum_sum_type]
  exact add_le_add (hwa w hw) (hwc w hw)

structure Stage (L : CutRoutine m) (G : Graph (n+1) m) (t : ℕ)
    (B : Bags n d) (H : Graph d m) (z : QVector m) (k : ℕ) where
  value : Numbered t G B H (real z)
  calls : ℕ
  exactCalls : calls = (L.build k H z).2

variable (L : CutRoutine m)

def build (k : ℕ) (h : Source t G B H (real z)) (hd : 2 ≤ d) (hk : d ≤ k) :
    Stage L G t B H z k := by
  induction k generalizing d z with
  | zero => omega
  | succ k ih =>
    by_cases hs : (L.candidates H z).Nonempty
    · let Y := L.pick H z hs
      let D := numbering Y.1 Y.2
      let E := H.inside Y.1
      have hy : Tight H (real z) Y.1 := L.pick_tight hs
      have h₁ := hy.1
      have h₂ := hy.2.1
      have h₃ : Y.1ᶜ.card+1 < d ∧ 2 ≤ Y.1ᶜ.card+1 := by
        rw [card_compl,Fintype.card_fin]; omega
      have hl : Source t G (B.left D) (quotient H D.left) (real (restrict E z)) := by
        rw [restrict_real]; exact h.left (rank_of_packing treePacking) D hy
      have hr : Source t G (B.right D) (quotient H D.right) (real (restrict Eᶜ z)) := by
        rw [restrict_real]; exact h.right (rank_of_packing treePacking) D hy
      let l := ih hl h₁ (by omega)
      let r := ih hr h₃.2 (by omega)
      refine ⟨mergeSites h D hy l.value r.value,
       l.calls + r.calls + Fintype.card (Closure.Triple d), ?_⟩
      rw [l.exactCalls,r.exactCalls]
      conv_rhs => rw [CutRoutine.build,dite_eq_left hs]
    · exact ⟨terminalRecords h hd (mt (L.found (by omega) h.poly) hs),Fintype.card (Closure.Triple d),
        by rw [CutRoutine.build,dite_eq_right hs]⟩

theorem build_bound (h : Source t G B H (real z)) (hd : 2 ≤ d) :
    (build L d h hd le_rfl).calls ≤ CutRoutine.batches d * d^3 :=
  (build L d h hd le_rfl).exactCalls.le.trans
    (L.build_spec d (by omega) le_rfl h.poly).2

end ThinTrees.Site
