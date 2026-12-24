module

public import ThinTrees.FormOracle

@[expose] public section
/-! # Vertex coordinates associated with prices (Section 2.6) -/

noncomputable section
namespace ThinTrees.Form
open Matrix Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P}

theorem price_le (hQ : Test Q) (e : P.Edge) :
    price (record P) (gamma t) Q e ≤ (gamma t : ℝ) *
      dist₀ (totalTest Q) (G.src (P.label e)) (G.dst (P.label e)) := by
  rw [price, dist₀,totalTest,sum_mul,trace_sum]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (fun i _ => trace_product_nonneg (hQ.psd i) (pair_psd _ _)) (mem_univ (some e)))
      (by positivity)

theorem dist₀_value (Y : Mat n) (a b : Vertex n) :
    dist₀ Y a b = direction a b ⬝ᵥ Y *ᵥ direction a b := by
  rw [dist₀,pair,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem quadratic_bound {Y : Mat n} (hy : Y.PosSemidef) (a b : Fin n → ℝ) :
    (a ⬝ᵥ Y *ᵥ b / Real.sqrt (b ⬝ᵥ Y *ᵥ b))^2 ≤ a ⬝ᵥ Y *ᵥ a := by
  have hn (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ Y *ᵥ x := by
    simpa only [star_trivial] using hy.dotProduct_mulVec_nonneg x
  rcases (hn b).eq_or_lt with h|h
  · simpa [← h] using hn a
  have he : b ⬝ᵥ Y *ᵥ a = a ⬝ᵥ Y *ᵥ b := by
    simpa only [star_trivial] using hy.isHermitian.star_dotProduct_mulVec_comm b a
  have hz := hn ((b ⬝ᵥ Y *ᵥ b) • a - (a ⬝ᵥ Y *ᵥ b) • b)
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,he] at hz
  rw [div_pow,Real.sq_sqrt h.le,div_le_iff₀ h]
  apply le_of_mul_le_mul_left _ h
  linarith only [hz]

def coord (Q : Blocks P) (v : Vertex n) : EuclideanSpace ℝ P.Edge :=
  WithLp.toLp 2 fun e =>
    let Y := Q (some e)
    let d := Frame.edge G ℝ (P.label e)
    (Frame.unitAt ℝ v ⬝ᵥ Y *ᵥ d) / Real.sqrt (d ⬝ᵥ Y *ᵥ d)

theorem coord_drop (Q : Blocks P) (a b : Vertex n) (e : P.Edge) :
    (coord Q a - coord Q b) e = direction a b ⬝ᵥ Q (some e) *ᵥ Frame.edge G ℝ (P.label e) /
      Real.sqrt (Frame.edge G ℝ (P.label e) ⬝ᵥ Q (some e) *ᵥ Frame.edge G ℝ (P.label e)) := by
  simp [coord,direction,sub_dotProduct,sub_div]

theorem own_coordinate (hQ : Test Q) (e : P.Edge) :
    price (record P) (gamma t) Q e = (gamma t : ℝ) *
      ((coord Q (G.src (P.label e)) - coord Q (G.dst (P.label e))) e)^2 := by
  let a := G.src (P.label e)
  let b := G.dst (P.label e)
  rw [price,coord_drop]
  change _ * dist₀ (Q (some e)) a b = _ * (direction a b ⬝ᵥ Q (some e) *ᵥ direction a b /
    Real.sqrt (direction a b ⬝ᵥ Q (some e) *ᵥ direction a b))^2
  rw [← dist₀_value,div_pow,Real.sq_sqrt (dist₀_nn (hQ.psd _) a b),sq,
    mul_self_div_self]

theorem coordinate_bound (hQ : Test Q) (a b : Vertex n) :
    ‖coord Q a - coord Q b‖^2 ≤ dist (totalTest Q) (eps T) a b := by
  have hn : 0 ≤ eps T := by unfold eps size; positivity
  refine le_trans ?_ (le_add_of_nonneg_right (a := dist₀ (totalTest Q) a b)
    (show (0:ℝ) ≤ if a = b then 0 else eps T by split <;> first | exact le_rfl | exact hn))
  rw [EuclideanSpace.norm_sq_eq,dist₀,totalTest,sum_mul,trace_sum,Fintype.sum_option]
  refine le_trans ?_ (le_add_of_nonneg_left (trace_product_nonneg (hQ.psd _) (pair_psd _ _)))
  apply sum_le_sum
  intro e _
  rw [Real.norm_eq_abs,sq_abs,coord_drop]
  exact (quadratic_bound (hQ.psd _) _ _).trans_eq (dist₀_value _ a b).symm

end ThinTrees.Form
