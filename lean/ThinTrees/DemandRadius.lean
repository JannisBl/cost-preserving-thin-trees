module

public import ThinTrees.DemandOrder

@[expose] public section

/-! # Integrating the charges of the center windows over the radius -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset MeasureTheory

namespace Window
variable {d : ℕ} (W : Window d) (C : Finset (Fin d))

lemma integrable : Integrable (W.charge C) := by
  refine integrable_finsetSum C fun c _ ↦ ?_
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by finiteness))

lemma charge_integral {z : ℝ} (hz : 0 ≤ z) (hw : ∀ c, W.upper c - W.lower c ≤ z) :
    (∫ r, W.charge C r) ≤ H C.card * z := by
  unfold charge
  rw [integral_finsetSum]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (index_sum C W.start) hz)
    rw [sum_mul]
    refine sum_le_sum fun c _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (max_le (hw _) hz) (by positivity)
  intro c _
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by finiteness))

end Window

variable {n m t N : ℕ} {P : Site n m} {M : Demand P N} {A : Tails P t}
  {D : Finset (Fin (P.rank+1))} {L : Metric P}

def centers (M : Demand P N) (A : Tails P t) (D : Finset (Fin (P.rank+1))) :=
  univ.image fun i : Fin N × Bool ↦ M.term A D i.1 i.2

lemma centers_card : (M.centers A D).card ≤ 2*N := by
  unfold centers
  exact card_image_le.trans (by simp [Nat.mul_comm])

lemma term_center (i b) : M.term A D i b ∈ M.centers A D :=
  mem_image.mpr ⟨(i,b),mem_univ _,rfl⟩

namespace Metric

variable (L) (C : Finset (Fin (P.rank+1)))

def low (i c) := L.d c i - L.p i / 2
def high (i c) := L.d c i + L.p i / 2

def siteWindow (i : Fin (P.rank+1)) : Window (P.rank+1) := ⟨L.low i,L.low i,L.high i⟩

def edgeWindow (e : Fin P.ne) : Window (P.rank+1) :=
  ⟨fun c ↦ min (L.low (P.H.src e) c) (L.low (P.H.dst e) c),
    fun c ↦ min (L.high (P.H.src e) c) (L.high (P.H.dst e) c),
    fun c ↦ max (L.low (P.H.src e) c) (L.low (P.H.dst e) c)⟩

def bill (D : Finset (Fin (P.rank+1))) (t : ℕ) (r : ℝ) :=
  (∑ e ∈ live P D, (L.edgeWindow e).charge C r) +
    (t:ℝ) * (∑ i ∈ Dᶜ, (L.siteWindow i).charge C r)

lemma bill_nonneg (r : ℝ) : 0 ≤ L.bill C D t r :=
  add_nonneg (sum_nonneg fun _ _ ↦ Window.charge_nonneg _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ Window.charge_nonneg _ _ _))

variable {L}

lemma Feasible.edge_width (h : L.Feasible D) {e} (he : e ∈ live P D) (c) :
    (L.edgeWindow e).upper c - (L.edgeWindow e).lower c ≤ L.z e := by
  have h₁ := h.tri c (P.H.src e) (P.H.dst e)
  have h₂ := h.tri c (P.H.dst e) (P.H.src e)
  rw [h.symm (P.H.dst e) (P.H.src e)] at h₂
  have hx := h.link e he
  have ha := h.pnn (P.H.src e)
  have hb := h.pnn (P.H.dst e)
  have hz := h.znn e
  simp only [edgeWindow,low,high,max_def,min_def]
  split_ifs <;> linarith

lemma Feasible.bill_integral (h : L.Feasible D) :
    Integrable (L.bill C D t) ∧ (∫ r, L.bill C D t r) ≤ H C.card * L.cost D t := by
  have h₁ := integrable_finsetSum (live P D) (fun e _ ↦ (L.edgeWindow e).integrable C)
  have h₂ := integrable_finsetSum Dᶜ (fun i _ ↦ (L.siteWindow i).integrable C)
  refine ⟨h₁.add (h₂.const_mul (t:ℝ)),?_⟩
  unfold bill
  rw [integral_add h₁ (h₂.const_mul (t:ℝ)),integral_const_mul,
    integral_finsetSum _ (fun e _ ↦ (L.edgeWindow e).integrable C),
    integral_finsetSum _ (fun i _ ↦ (L.siteWindow i).integrable C),cost,mul_add,
    mul_left_comm (H C.card) (t:ℝ),mul_sum (a := H C.card)]
  refine add_le_add (sum_le_sum fun e he ↦ (L.edgeWindow e).charge_integral C (h.znn e)
    (h.edge_width he)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ (L.siteWindow i).charge_integral C (h.pnn i) ?_
  intro c
  simp only [siteWindow,low,high]
  linarith

lemma Feasible.radius {R : ℝ} (h : L.Feasible D) (hR : 0 < R)
    (hN : 0 < N) (hC : C.card ≤ 2*N) (hsmall : L.cost D t < factor t N) :
    ∃ r ∈ Set.Icc R (2*R), L.bill C D t r < H (2*N) * factor t N / R := by
  obtain ⟨hint,hbound⟩ := h.bill_integral (t := t) C
  have hlt := (hbound.trans
    (mul_le_mul_of_nonneg_right (H_mono hC) (h.cost_nonneg t))).trans_lt
    (mul_lt_mul_of_pos_left hsmall (H_pos (by omega)))
  by_contra! hf
  let B := H (2*N) * factor t N / R
  have hle : (Set.Icc R (2*R)).indicator (fun _ ↦ B) ≤ L.bill C D t := by
    intro r
    rw [Set.indicator]
    split
    · exact hf _ (by assumption)
    exact L.bill_nonneg C _
  have hi := integral_mono ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by finiteness))) hint hle
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,smul_eq_mul,
    show 2*R-R = R by ring,max_eq_left hR.le] at hi
  exact hlt.not_ge ((show H (2*N) * factor t N = R*B by unfold B; field_simp).le.trans hi)

end Metric
end ThinTrees.Site.Demand
