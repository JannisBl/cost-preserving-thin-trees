module

public import ThinTrees.DemandCut

@[expose] public section

/-! # Passing all tests certifies all original cuts simultaneously -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

variable {n m t N : ℕ} {G : Graph (n+1) m} {P : Site n m} {M : Demand P N} {A : Tails P t}

lemma factor_le_sqrt {k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    factor t N * k ≤ (kappa t : ℝ) * Real.sqrt k := by
  have hh : Real.sqrt k ≤ ⌈Real.sqrt N⌉₊ :=
    (Real.sqrt_le_sqrt (by exact_mod_cast hk)).trans (Nat.le_ceil _)
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_trans (Real.mul_self_sqrt (Nat.cast_nonneg k)).ge
    (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))

lemma touch_cost (hN : 0 < N) (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t)
    (D W : Finset (Fin (P.rank+1))) (hd : D.card ≤ 1) :
    factor t N * (M.touch A D W).card ≤ 4 * ((t:ℝ) * W.card) := by
  have hle : (M.touch A D W).card ≤ N := by simpa using card_le_univ (M.touch A D W)
  refine (factor_le_sqrt hN hle).trans ?_
  have hp : ((M.touch A D W).card : ℝ) ≤ 4 * (t:ℝ) * W.card := by
    exact_mod_cast M.touch_bound A D hd W
  have hs : Real.sqrt (M.touch A D W).card ≤ 2 * Real.sqrt t * W.card := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,hp.trans ?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh : (W.card:ℝ) ≤ (W.card:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) t)]
  refine (mul_le_mul hk hs (by positivity) (by positivity)).trans ?_
  nlinarith only [congrArg (fun z ↦ z * (W.card:ℝ)) (Real.mul_self_sqrt (Nat.cast_nonneg t))]

def Certificate (G : Graph (n+1) m) (M : Demand P N) (t : ℕ) : Prop :=
  ∀ s, factor t N * (M.separated G s).card ≤ P.crossings s + 5 * P.branchCost s t

theorem Passes.certificate (h : M.Passes A) (hc : P.Compatible G) (hN : 0 < N)
    (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t) : M.Certificate G t := by
  intro s
  have hh := (h _ (deleted_size P s)).lower (cut_feasible P s)
  have he := touch_cost (M := M) (A := A) hN hk _ (mixedSites P s) (deleted_size P s)
  rw [mixed_cost] at he
  refine (mul_le_mul_of_nonneg_left (count_length s M A hc) (factor_nonneg _ _)).trans ?_
  rw [mul_add]
  linarith only [hh,he,cut_cost (t := t) P s]

end ThinTrees.Site.Demand
