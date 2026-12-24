module

public import ThinTrees.DemandOrdering
public import ThinTrees.DemandClusters

@[expose] public section

/-! # Applying conditional expectations to both kinds of rounding events -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

namespace Window
variable {d : ℕ} (W : Window d) (C : Finset (Fin d)) (r z : ℝ)

def weight (c : Fin d) := if r ∈ Set.Icc (W.lower c) (W.upper c) then z else 0

lemma weight_expect (hz : 0 ≤ z) :
    (W.eligible C r).expect (W.weight r z) ≤ z * W.charge C r := by
  let E := W.eligible C r
  rw [expect_eq_sum_div_card,sum_div]
  unfold charge
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (show E ⊆ C from filter_subset _ _) ?_)
  · intro c hc
    have hc' := (mem_filter.mp hc).1
    have hindex : index C W.start c ≤ E.card := by
      refine card_le_card fun i hi ↦ ?_
      obtain ⟨hi,hle⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hle.trans (mem_filter.mp hc).2⟩
    by_cases hr : r ∈ Set.Icc (W.lower c) (W.upper c)
    · rw [weight,ite_eq_left hr,Set.indicator_of_mem hr,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left hz (Nat.cast_pos.mpr (index_pos W.start hc'))
        (Nat.cast_le.mpr hindex)
    rw [weight,ite_eq_right hr,Set.indicator_of_notMem hr,zero_div,mul_zero]
  intro c _ _
  rw [Set.indicator]
  split <;> positivity

end Window

section Application
variable {d : ℕ} {ι : Type} (I : Finset ι) (W : ι → Window d) (z : ι → ℝ)
  (C : Finset (Fin d)) (r : ℝ)

def Conditional (π : Equiv.Perm (Fin d)) :=
  Greedy.Picks I (fun i ↦ (W i).eligible C r) (fun i ↦ (W i).weight r (z i)) π C

lemma conditional_order (fees : ι → ℕ) (hw : ∀ i, (fees i:ℝ) = z i)
    (bad : Equiv.Perm (Fin d) → ι → ℝ) (hz : ∀ i ∈ I, 0 ≤ z i)
    (h : ∀ π i, i ∈ I → bad π i ≤ 0 ∨
      ∃ c, Wins ((W i).eligible C r) π c ∧ r ∈ Set.Icc ((W i).lower c) ((W i).upper c) ∧
        bad π i ≤ z i) :
    ∃ π, Conditional I W z C r π ∧ ∑ i ∈ I, bad π i ≤ ∑ i ∈ I, z i * (W i).charge C r := by
  let E := fun i ↦ (W i).eligible C r
  let w := fun i ↦ (W i).weight r (z i)
  let u := fun i c => if r ∈ Set.Icc ((W i).lower c) ((W i).upper c) then fees i else 0
  have hew : (fun i j => (u i j : ℝ)) = w := by
    funext i c
    simp [u,w,Window.weight,hw]
  let π := Greedy.arrange I E u C.card C 1
  have hπ : Greedy.Picks I E w π C := by
    rw [← hew]
    exact (Greedy.arrange_spec I E u C.card C 1 le_rfl).1
  have hzero (i) (hi : i ∈ I) (he : E i = ∅) : bad π i ≤ 0 := by
    rcases h π i hi with ha | ⟨c,hc,_⟩
    · exact ha
    have hc' : c ∈ E i := hc.1
    simp [he] at hc'
  have hle (i) (hi : i ∈ I) (a) (ha : a ∈ E i) (hf : ∀ b ∈ E i, π a ≤ π b) :
      bad π i ≤ w i a := by
    rcases h π i hi with hb | ⟨c,hc,hr,hb⟩
    · unfold w Window.weight
      split
      · exact hb.trans (hz i hi)
      exact hb
    obtain rfl := hc.unique ⟨ha,hf⟩
    unfold w Window.weight
    rw [ite_eq_left hr]
    exact hb
  have heq : Greedy.pending I E C = I := filter_true_of_mem (fun _ _ ↦ filter_subset _ _)
  have hh := hπ.bound (bad π) hzero hle
  unfold Greedy.potential at hh
  rw [heq] at hh
  exact ⟨π,hπ,hh.trans (sum_le_sum fun i hi ↦ (W i).weight_expect C r _ (hz i hi))⟩

end Application

namespace Metric
variable {n m : ℕ} {P : Site n m} (L : Metric P)
  (C D : Finset (Fin (P.rank+1))) (r : ℝ) (t : ℕ)

def events (P : Site n m) (D : Finset (Fin (P.rank+1))) := disjSum (live P D) Dᶜ

def windows := Sum.elim L.edgeWindow L.siteWindow

def weights (P : Site n m) (t : ℕ) : Fin P.ne ⊕ Fin (P.rank+1) → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ t)

def CondOrder := Conditional (events P D) L.windows (weights P t) C r

theorem greedy_order :
    ∃ π, L.CondOrder C D r t π ∧
      (((live P D).filter (L.cutLink C r π)).card : ℝ) +
        t * ((Dᶜ.filter (L.omits C r π)).card:ℝ) ≤ L.bill C D t r := by
  let bad := fun π ↦ Sum.elim
    (fun e ↦ if L.cutLink C r π e then (1:ℝ) else 0)
    (fun i ↦ if L.omits C r π i then (t:ℝ) else 0)
  have hn (i) (_ : i ∈ events P D) : 0 ≤ weights P t i := by
    cases i <;> simp [weights]
  have he (π) (i) (_ : i ∈ events P D) : bad π i ≤ 0 ∨
      ∃ c, Wins ((L.windows i).eligible C r) π c ∧
        r ∈ Set.Icc ((L.windows i).lower c) ((L.windows i).upper c) ∧
        bad π i ≤ weights P t i := by
    cases i with
    | inl e =>
      by_cases h : L.cutLink C r π e
      · obtain ⟨c,hc,hr⟩ := L.link_event C r π e h
        exact Or.inr ⟨c,hc,hr,by simp [bad,weights,h]⟩
      exact Or.inl (by simp [bad,h])
    | inr i =>
      by_cases h : L.omits C r π i
      · obtain ⟨c,hc,hr⟩ := L.omit_event C r π i h
        exact Or.inr ⟨c,hc,hr,by simp [bad,weights,h]⟩
      exact Or.inl (by simp [bad,h])
  obtain ⟨π,hπ,hb⟩ := conditional_order (events P D) L.windows (weights P t) C r
    (Sum.elim (fun _ => 1) (fun _ => t)) (by intro i; cases i <;> simp [weights]) bad hn he
  refine ⟨π,hπ,?_⟩
  simp only [events,sum_disjSum,bad,windows,weights,Sum.elim_inl,Sum.elim_inr,one_mul] at hb
  rw [sum_boole,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (t:ℝ),← mul_sum] at hb
  exact hb

end Metric
end ThinTrees.Site.Demand
