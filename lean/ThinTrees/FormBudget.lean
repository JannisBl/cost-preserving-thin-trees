module

public import ThinTrees.FormScale

@[expose] public section

/-! # The polynomial normalization in the matrix response argument -/

noncomputable section
namespace ThinTrees.Form
open Matrix Finset Filter
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
variable {P : Pool T} {Y : Mat n} {C K : ℝ}

def eps (T : Pack G x t) := 1 / (100 * ((n:ℝ)+1)^2 * size T)
def margin (n : ℕ) := 1 / (10 * ((n:ℝ)+1)^2)
def coeff (T : Pack G x t) := (2 * (gamma t : ℝ) * size T + 1) / eps T
def cap (P : Pool T) :=
  max (3 * coeff T) (size T + 6 * Fintype.card P.Edge * (kappa t : ℝ))

/-- Here n is the dimension after grounding. There are n + 1 vertices. -/
def budget (T : Pack G x t) := (100 * (1 + ((n:ℝ)+1) + size T))^12

theorem vertex_energy (T : Pack G x t) (ht : 0 < t) (hy : Y.PosSemidef) (h1 : Y.trace = 1) :
    1 ≤ ((n:ℝ)+1)^2 * (Y * T.lap).trace := by
  have hp := trace_product_nonneg hy (T.lap_pos ht).posSemidef
  exact (D₀_lower T ht hy h1).trans (mul_le_mul_of_nonneg_right
    (by gcongr; exact le_add_of_nonneg_right zero_le_one) hp)

theorem size_trees (T : Pack G x t) : size T = (t:ℝ) * n := by
  simp only [size, Pack.usage, Nat.cast_sum]
  rw [sum_comm]
  simp [← Nat.cast_sum, sum_mark, Frame.tree_card G (T _).property.1]

theorem budget_pos (T : Pack G x t) : 0 < budget T := by
  rw [budget, size_trees]
  positivity

private theorem ceil_power (t : ℕ) (ht : 0 < t) (a : ℝ) (ha : a ≤ 1) :
    (⌈(t:ℝ)^a⌉₊ : ℝ) ≤ t := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  exact_mod_cast Nat.ceil_le.mpr (show (t:ℝ)^a ≤ t by
    simpa using Real.rpow_le_rpow_of_exponent_le h ha)

private theorem dominate {s : ℝ} (hs : 1 ≤ s) :
    s*s * (max (3*((2*s*s+1) * (100*s^2*s))) (s+6*s*s) + s*(1+s)) ≤
      (100*s)^12 := by
  have hu (j : ℕ) (hj : j ≤ 12) := pow_le_pow_right₀ hs hj
  have h₁ := hu 3 (by decide)
  have h₂ := hu 4 (by decide)
  have h₃ := hu 5 (by decide)
  have h₄ := hu 7 (by decide)
  have h₅ := one_le_pow₀ hs (n := 12)
  rcases max_choice (3*((2*s*s+1) * (100*s^2*s))) (s+6*s*s) with h|h <;>
    rw [h] <;> linarith only [h₁,h₂,h₃,h₄,h₅]

theorem budget_bound (P : Pool T) (hn : 0 < n) (ht : 0 < t) :
    (Fintype.card (Fin n × Option P.Edge) : ℝ) *
      (cap P + (gamma t:ℝ) * (1 + allowance t)) ≤ budget T := by
  have hsize : (t:ℝ) ≤ size T := by
    rw [size_trees]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
  have hcard : (Fintype.card P.Edge : ℝ) ≤ size T := by
    simpa [size] using P.subset (fun _ => 1) (fun _ => by norm_num)
  let s := 1 + ((n:ℝ)+1) + size T
  have h₀ : 0 ≤ size T := (Nat.cast_nonneg _).trans hsize
  have hs : 1 ≤ s := by unfold s; linarith
  have hn' : (n:ℝ)+1 ≤ s := by unfold s; linarith
  have hn'' : (n:ℝ) ≤ s := by linarith
  have hc : (Fintype.card P.Edge:ℝ)+1 ≤ s := by unfold s; linarith
  have hc' : (Fintype.card P.Edge:ℝ) ≤ s := by linarith
  have ha : size T ≤ s := by unfold s; linarith
  have hg : (gamma t : ℝ) ≤ s := (ceil_power t ht _ (by norm_num)).trans (hsize.trans ha)
  have hk : (kappa t : ℝ) ≤ s := (ceil_power t ht _ (by norm_num)).trans (hsize.trans ha)
  have hb : (allowance t : ℝ) ≤ s := (ceil_power t ht _ (by norm_num)).trans (hsize.trans ha)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, cap, coeff, eps, one_div, div_inv_eq_mul]
  refine le_trans ?_ (dominate hs)
  gcongr

end ThinTrees.Form
