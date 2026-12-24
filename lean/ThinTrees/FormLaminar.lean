module

public import ThinTrees.FormCluster

@[expose] public section

/-! # Length charging for one residue class of removed clusters -/

noncomputable section
namespace ThinTrees.Form.Tour
open Finset MeasureTheory
open scoped Classical
variable {V E : Type} [Fintype E] {d : V → V → ℝ} {a : ℝ}
variable {A S : Finset (Cluster V)} {b c : Cluster V} {u v : V}
variable (W : Walk d E)

def shadow (d : V → V → ℝ) (u : V) (b : Cluster V) :=
  Set.Icc (d u b.anchor - 1001*b.r) (d u b.anchor + 1001*b.r)

def newArc (W : Walk d E) (a : ℝ) (A : Finset (Cluster V)) (c : Cluster V)
    (u : V) (e : E) := Set.Icc
  (d u (W.src e) + paid W a A e)
  (d u (W.src e) + paid W a (next d a c A) e)

namespace Step
variable (h : Step d a c A)
include h

omit [Fintype E] in
theorem cover (hu : u ∈ c.points) {r : ℝ} (hr : r ∈ Set.Ico 0 (radius a c)) :
    (∃ b ∈ A, touches d a c u b ∧ r ∈ shadow d u b) ∨
    (∃ e, d u (W.src e) ≤ radius a c ∧ r ∈ newArc W a A c u e) := by
  obtain ⟨v,hv⟩ := h.good.far u hu
  let s := fun z => decide (d u z ≤ r)
  obtain ⟨e,hp,hq⟩ := W.exits s ⟨u,v,by simp [s,h.valid.metric.diag,hr.1,
    not_le.mpr (hr.2.trans hv)]⟩
  simp only [s,decide_eq_true_eq,decide_eq_false_iff_not,not_le] at hp hq
  have hx := h.valid.metric.tri u (W.src e) (W.dst e)
  have h0 : 0 < radius a c := hr.1.trans_lt hr.2
  by_cases he : r - d u (W.src e) < paid W a A e
  · left
    obtain ⟨b,hb,z,hz,hd⟩ := paid_of_pos W ((sub_nonneg.mpr hp).trans_lt he)
    have h₁ := h.valid.metric.tri u (W.src e) z
    rw [h.valid.metric.symm (W.src e) z] at h₁
    have h₂ := h.valid.metric.tri u b.anchor z
    rw [h.valid.metric.symm b.anchor z] at h₂
    refine ⟨b,hb,⟨z,hz,?_⟩,?_,?_⟩
    · linarith only [h₁,hd,he,hp,hr.2]
    · linarith only [h₁,hd,he,hp,h.small hb,h.valid.metric.tri u z b.anchor,
        (h.prior hb).close z hz]
    · linarith only [h₂,hd,he,h.small hb,h.valid.metric.tri u z (W.src e),
        (h.prior hb).close z hz]
  · right
    refine ⟨e,hp.trans hr.2.le,by linarith only [he],?_⟩
    have hle : r - d u (W.src e) ≤ edge W e := by unfold edge; linarith only [hx,hq]
    have hp' : r - d u (W.src e) ≤ paid W a (next d a c A) e :=
      pay W (mem_insert_self _ _) hu hle (by linarith only [hr.2,h0])
    linarith only [hp']

theorem charge (hu : u ∈ c.points) : radius a c ≤
    (∑ b ∈ A with touches d a c u b, diameter b) +
    (∑ e with d u (W.src e) ≤ radius a c,
      (paid W a (next d a c A) e - paid W a A e)) := by
  let B := A.filter (touches d a c u)
  let F := univ.filter fun e => d u (W.src e) ≤ radius a c
  let X := ⋃ b ∈ B, shadow d u b
  let Y := ⋃ e ∈ F, newArc W a A c u e
  have hx : volume X < ⊤ := measure_biUnion_lt_top (finite_toSet B)
    (fun b _ => by unfold shadow; finiteness)
  have hy : volume Y < ⊤ := measure_biUnion_lt_top (finite_toSet F)
    (fun e _ => by unfold newArc; finiteness)
  have hsub : Set.Ico 0 (radius a c) ⊆ X ∪ Y := by
    intro r hr
    rcases h.cover W hu hr with ⟨b,hb,ht,hs⟩|⟨e,he,hf⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨b,mem_filter.mpr ⟨hb,ht⟩,hs⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,hf⟩)
  have hle := (measureReal_mono hsub (measure_union_lt_top hx hy).ne).trans
    (measureReal_union_le X Y)
  rw [Real.volume_real_Ico,sub_zero] at hle
  refine ((le_max_left _ _).trans hle).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun b hb => ?_)
    unfold shadow diameter
    rw [Real.volume_real_Icc]
    have := (h.prior (mem_filter.mp hb).1).pos
    exact max_le (by linarith) (by positivity)
  · refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun e _ => ?_)
    unfold newArc
    rw [Real.volume_real_Icc,add_sub_add_left_eq_sub]
    exact max_le le_rfl (sub_nonneg.mpr (h.paid_mono W e))

omit [Fintype E] in
theorem only_one (p : V) (hu : u ∈ c.points) (hu' : d u p ≤ radius a c)
    (hv : v ∈ c.points) (hv' : d v p ≤ radius a c) : u = v := by
  by_contra hne
  have ht := h.valid.metric.tri u p v
  rw [h.valid.metric.symm p v] at ht
  unfold radius at hu' hv'
  linarith only [h.good.sep u hu v hv hne,hu',hv',ht,mul_pos h.valid.pos h.good.pos]

omit [Fintype E] in
theorem sum_children :
    (∑ u ∈ c.points, ∑ b ∈ A with touches d a c u b, diameter b) =
      ∑ b ∈ A with child d a c b, diameter b := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  by_cases ht : child d a c b
  · rw [ite_eq_left ht]
    obtain ⟨u,hu,ht⟩ := ht
    rw [sum_eq_single_of_mem u hu,ite_eq_left ht]
    intro v hv hne
    exact ite_eq_right (fun ht' => hne (h.unique hb hv ht' hu ht))
  · rw [ite_eq_right ht]
    exact sum_eq_zero fun u hu => ite_eq_right fun ht' => ht ⟨u,hu,ht'⟩

theorem sum_arcs :
    (∑ u ∈ c.points, ∑ e with d u (W.src e) ≤ radius a c,
      (paid W a (next d a c A) e - paid W a A e)) ≤
      ∑ e, (paid W a (next d a c A) e - paid W a A e) := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases ht : ∃ u ∈ c.points, d u (W.src e) ≤ radius a c
  · obtain ⟨u,hu,ht⟩ := ht
    rw [sum_eq_single_of_mem u hu,ite_eq_left ht]
    exact fun v hv hne => ite_eq_right fun ht' => hne (h.only_one _ hv ht' hu ht)
  · rw [sum_eq_zero (fun u hu => ite_eq_right (fun ht' => ht ⟨u,hu,ht'⟩))]
    exact sub_nonneg.mpr (h.paid_mono W e)

/-- The child diameters and the new arc lengths pay both the new diameter
and half of the sum of the small radii. -/
theorem telescope :
    mass a c + (∑ b ∈ next d a c A, diameter b) + (∑ e, paid W a A e) ≤
      (∑ b ∈ A, diameter b) + (∑ e, paid W a (next d a c A) e) := by
  have hc := sum_le_sum (s := c.points) fun u hu => h.charge W hu
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,h.sum_children] at hc
  have ha := h.sum_arcs W
  rw [sum_sub_distrib] at ha
  have hh : c ∉ A.filter (fun b => ¬ child d a c b) :=
    fun he => h.fresh (mem_filter.mp he).1
  unfold next at *
  rw [sum_insert hh,← sum_filter_add_sum_filter_not A (child d a c) diameter]
  have hd := h.good.dense
  unfold mass at *
  linarith only [hc,ha,hd]

end Step

theorem Family.live (h : Family d a S) :
    ∃ A ⊆ S, (∑ c ∈ S, mass a c) + (∑ b ∈ A, diameter b) ≤ ∑ e, paid W a A e := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · refine ⟨∅,Subset.rfl,?_⟩
      rw [sum_empty,sum_empty,zero_add]
      exact sum_nonneg fun _ _ => paid_nn W _ _ _
    obtain ⟨c,hc,hm⟩ := exists_max_image S Cluster.r hne
    obtain ⟨A,hA,ha⟩ := ih (S.erase c) (erase_ssubset hc) (h.sub (erase_subset _ _))
    have has : insert c A ⊆ S := insert_subset hc (hA.trans (erase_subset _ _))
    have hs : Step d a c A := ⟨h.sub has,fun hh => notMem_erase _ _ (hA hh),
      fun b hb => hm b (mem_of_mem_erase (hA hb))⟩
    refine ⟨next d a c A,insert_subset hc ((filter_subset _ _).trans
      (hA.trans (erase_subset _ _))),?_⟩
    rw [sum_erase_eq_sub hc] at ha
    linarith only [ha,hs.telescope W]

theorem Family.total (h : Family d a S) :
    ∑ c ∈ S, mass a c ≤ ∑ e, edge W e := by
  obtain ⟨A,hA,ha⟩ := h.live W
  have hd : 0 ≤ ∑ b ∈ A, diameter b := sum_nonneg fun b hb =>
    mul_nonneg (by norm_num) (h.good b (hA hb)).pos.le
  exact (le_add_of_nonneg_right hd).trans (ha.trans (sum_le_sum fun e _ => paid_le W h.metric _ _ e))

end ThinTrees.Form.Tour
