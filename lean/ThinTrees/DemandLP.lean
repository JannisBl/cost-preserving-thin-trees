module

public import ThinTrees.Demand

@[expose] public section

/-! # The normalized pseudometric program for one test graph -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

variable {n m t N : ℕ} {P : Site n m}

structure Metric (P : Site n m) where
  d : Fin (P.rank+1) → Fin (P.rank+1) → ℝ
  z : Fin P.ne → ℝ
  p : Fin (P.rank+1) → ℝ

namespace Metric
variable (L : Metric P) (D : Finset (Fin (P.rank+1)))

def live (P : Site n m) (D : Finset (Fin (P.rank+1))) :=
  univ.filter fun i ↦ P.H.src i ∉ D ∧ P.H.dst i ∉ D

def cost (t : ℕ) := (∑ e ∈ live P D, L.z e) + t * (∑ i ∈ Dᶜ, L.p i)

def length (M : Demand P N) (A : Tails P t) :=
  ∑ i, L.d (M.term A D i true) (M.term A D i false)

structure Feasible : Prop where
  nonneg : ∀ i j, 0 ≤ L.d i j
  diag : ∀ i, L.d i i = 0
  symm : ∀ i j, L.d i j = L.d j i
  tri : ∀ i j k, L.d i k ≤ L.d i j + L.d j k
  znn : ∀ e, 0 ≤ L.z e
  pnn : ∀ i, 0 ≤ L.p i
  deletion : D.Nonempty → ∀ i, L.p i = 0
  link : ∀ e ∈ live P D, L.d (P.H.src e) (P.H.dst e) ≤
    L.z e + (L.p (P.H.src e) + L.p (P.H.dst e))/2

def scale (a : ℝ) : Metric P :=
  ⟨fun i j ↦ L.d i j / a,fun e ↦ L.z e / a,fun i ↦ L.p i / a⟩

variable {L D}

lemma Feasible.scale {a : ℝ} (h : L.Feasible D) (ha : 0 < a) : (L.scale a).Feasible D where
  nonneg i j := div_nonneg (h.nonneg i j) ha.le
  diag i := by simp [Metric.scale,h.diag]
  symm i j := congrArg (· / a) (h.symm _ _)
  tri i j k := by
    simp only [Metric.scale,← add_div]
    exact div_le_div_of_nonneg_right (h.tri _ _ _) ha.le
  znn e := div_nonneg (h.znn e) ha.le
  pnn i := div_nonneg (h.pnn i) ha.le
  deletion hd i := by simp [Metric.scale,h.deletion hd]
  link e he := by
    simp only [Metric.scale,← add_div]
    convert div_le_div_of_nonneg_right (h.link e he) ha.le using 1
    ring

lemma Feasible.cost_nonneg (h : L.Feasible D) (t : ℕ) : 0 ≤ L.cost D t :=
  add_nonneg (sum_nonneg fun e _ ↦ h.znn e)
    (mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ h.pnn i))

lemma scale_cost (a : ℝ) : (L.scale a).cost D t = L.cost D t / a := by
  simp only [cost,scale,← sum_div,mul_div_assoc,add_div]

lemma scale_length (M : Demand P N) (A : Tails P t) (a : ℝ) :
    (L.scale a).length D M A = L.length D M A / a := by
  simp only [length,scale,sum_div]

end Metric

def factor (t N : ℕ) : ℝ := (kappa t : ℝ) / ⌈Real.sqrt N⌉₊

def Pass (M : Demand P N) (A : Tails P t) (D : Finset (Fin (P.rank+1))) : Prop :=
  ∀ L : Metric P, L.Feasible D → L.length D M A = 1 → factor t N ≤ L.cost D t

def Passes (M : Demand P N) (A : Tails P t) : Prop :=
  ∀ D : Finset (Fin (P.rank+1)), D.card ≤ 1 → M.Pass A D

lemma factor_nonneg (t N : ℕ) : 0 ≤ factor t N := by unfold factor; positivity

lemma Pass.lower {M : Demand P N} {A : Tails P t} {D : Finset (Fin (P.rank+1))}
    {L : Metric P} (h : M.Pass A D) (hf : L.Feasible D) :
    factor t N * L.length D M A ≤ L.cost D t := by
  by_cases hp : 0 < L.length D M A
  · have ha := h _ (hf.scale hp) (by rw [Metric.scale_length,div_self hp.ne'])
    rw [Metric.scale_cost] at ha
    exact (le_div_iff₀ hp).mp ha
  exact (mul_nonpos_of_nonneg_of_nonpos (factor_nonneg _ _) (le_of_not_gt hp)).trans
    (hf.cost_nonneg t)

end ThinTrees.Site.Demand
