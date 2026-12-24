module

public import ThinTrees.ResponsePenalty

@[expose] public section

/-! # The nonmetric branch, chosen by a rational scan of triples -/

noncomputable section
namespace ThinTrees.Refined
open Form Finset Matrix

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} (R : Panel P)

abbrev Triple (n : ℕ) := Vertex n × Vertex n × Vertex n

def sideQ (u v : Vertex n) := Form.Prices.diagonal (totalQ R) u v

def violates (a : Triple n) := decide
  (sideQ R a.1 a.2.1 + sideQ R a.2.1 a.2.2 + Form.Prices.epsilonQ n t < sideQ R a.1 a.2.2)

def violation := (univ : Finset (Triple n)).toList.find? (violates R)

def triResponse (t : ℕ) (v : Triple n) : QMat n :=
  ((2 * (up t 1 12:ℚ) * (t*n:ℕ) + 1) / Form.Prices.epsilonQ n t) • triQ v.1 v.2.2 v.2.1 v.2.1

theorem epsilon_eq (T : Pack G x t) : (Form.Prices.epsilonQ n t:ℝ) = eps T := by
  simp [Form.Prices.epsilonQ,eps,size_trees]

theorem side_eq (u v : Vertex n) : (sideQ R u v:ℝ) = dist₀ (totalTest (asBlocks R)) u v :=
  Form.Prices.diagonal_eq _ _ (fun i j => congrArg (fun X => X i j) (total_cast R)) u v

theorem violates_iff (v : Triple n) :
    let Y := totalTest (asBlocks R)
    violates R v = true ↔
      dist₀ Y v.1 v.2.1 + dist₀ Y v.2.1 v.2.2 + eps T < dist₀ Y v.1 v.2.2 := by
  intro Y
  rw [violates,decide_eq_true_eq,← Rat.cast_lt (K := ℝ)]
  simp only [Rat.cast_add,side_eq,epsilon_eq T,Y]

theorem passed (he : violation R = none) : Triangle (totalTest (asBlocks R)) (eps T) := by
  intro a b c
  exact le_of_not_gt (fun h => List.find?_eq_none.mp he (a,b,c) (by simp)
    ((violates_iff R _).mpr h))

theorem tri_eq (T : Pack G x t) (v : Triple n) :
    liftMatrix (triResponse t v) = coeff T • tri v.1 v.2.2 v.2.1 v.2.1 := by
  ext i j
  simp only [liftMatrix,Matrix.map_apply,triResponse,Matrix.smul_apply,smul_eq_mul,
    Rat.cast_mul,Rat.cast_div,Rat.cast_add,tri_cast,epsilon_eq T,Rat.cast_one,Rat.cast_natCast,
    Rat.cast_ofNat,(power_parameters t).1,coeff,size_trees,Nat.cast_mul]

theorem tri_safe (hn : 0 < n) (ht : 0 < t) (hQ : Test (asBlocks R)) {v : Triple n}
    (he : violation R = some v) : Safe R (triResponse t v) := by
  have hv := List.find?_some he
  obtain ⟨a,b,c⟩ := v
  have h := (violates_iff R (a,b,c)).mp hv
  have hc := coeff_nn T hn ht
  constructor
  · rw [tri_eq T]
    exact (tri_integral _ _ _ _).smul (coeff_grid T _)
  · rw [tri_eq T]
    exact (tri_symm _ _ _ _).smul (star_trivial _)
  · intro s
    rw [tri_eq T]
    have hs : Marked.cut s a c - Marked.cut s a b - Marked.cut s c b ≤ 0 := by
      unfold Marked.cut
      cases s a <;> cases s b <;> cases s c <;> norm_num
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,tri,sub_mulVec,dotProduct_sub,pair_cut]
    exact (mul_nonpos_of_nonneg_of_nonpos hc hs).trans
      (mul_nonneg (by norm_num) (load_nn T s))
  · intro i j
    rw [tri_eq T,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (tri_entry _ _ _ _ _ _) hc).trans
      (by rw [mul_comm]; exact le_max_left _ _)
  · intro _
    rw [gain_cast,tri_eq T]
    let Y := totalTest (asBlocks R)
    have he : dist₀ Y b c = dist₀ Y c b := by simpa [Form.dist] using dist_symm Y 0 b c
    change dist₀ Y a b + dist₀ Y b c + eps T < dist₀ Y a c at h
    rw [he] at h
    have hb : 2 * (gamma t : ℝ) * Form.size T + 1 ≤ (Y * (coeff T • tri a c b b)).trace := by
      have hs := mul_le_mul_of_nonneg_left
        (show eps T ≤ dist₀ Y a c - dist₀ Y a b - dist₀ Y c b by linarith only [h]) hc
      rw [show coeff T * eps T = _ from div_mul_cancel₀ _ (eps_pos T hn ht).ne'] at hs
      simpa only [tri,Matrix.mul_smul,Matrix.mul_sub,trace_smul,trace_sub,smul_eq_mul,dist₀] using hs
    have hμ : margin n ≤ 1 := by
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [margin,div_le_iff₀ (by positivity)]
      nlinarith
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (allowance t)) (Hstar_nn P (price_nn hQ))
    exact hμ.trans (le_add_of_le_of_nonneg (by linarith only [hb,price_sum_le hQ]) h0)

end ThinTrees.Refined
