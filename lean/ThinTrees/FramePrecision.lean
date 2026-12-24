module

public import ThinTrees.RationalLDL
public import ThinTrees.Radical

@[expose] public section
/-! # Approximating the quotient frame to prescribed absolute precision -/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset Elimination

variable {n m b : ℕ} {G : Graph (n+1) m}

def rationalS (G : Graph (n+1) m) (q : Weights m) :=
  ∑ e, q e • vecMulVec (edge G ℚ e) (edge G ℚ e)

theorem cast_edge (G : Graph (n+1) m) (e : Fin m) (i : Fin n) :
    (edge G ℚ e i : ℝ) = edge G ℝ e i := by
  have h (a : Fin (n+1)) : (unitAt ℚ a i : ℝ) = unitAt ℝ a i := by
    cases a using Fin.cases <;> simp [unitAt,Pi.single_apply,apply_ite]
  simp [edge,h]

theorem cast_S (G : Graph (n+1) m) (q : Weights m) :
    castM (rationalS G q) = S G (lift q) := by
  ext i j
  simp only [S,form,rationalS,castM,map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply,Rat.cast_sum,Rat.cast_mul,lift,cast_edge]

def whitening (A : Matrix (Fin n) (Fin n) ℚ) :=
  (diagonal fun i => (Real.sqrt (pivot A i))⁻¹) * castM (factor A)

theorem whitening_eq {A : Matrix (Fin n) (Fin n) ℚ} (h : A.PosDef) :
    whitening A * castM A * (whitening A)ᵀ = 1 ∧
    (whitening A)ᵀ * whitening A = (castM A)⁻¹ := by
  let D := diagonal fun i => (Real.sqrt (pivot A i))⁻¹
  let L := castM (factor A)
  have hw : whitening A * castM A * (whitening A)ᵀ = 1 := by
    rw [whitening,transpose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc D L,
      Matrix.mul_assoc D (L * castM A),cast_identity A h,
      diagonal_transpose,diagonal_mul_diagonal,diagonal_mul_diagonal]
    refine (congrArg diagonal (funext fun i => ?_)).trans diagonal_one
    change (Real.sqrt (pivot A i))⁻¹ * (pivot A i:ℝ) * (Real.sqrt (pivot A i))⁻¹ = 1
    have hp : 0 < (pivot A i:ℝ) := by exact_mod_cast pivot_pos A h i
    have hs := Real.sqrt_pos.mpr hp
    field_simp
    exact (Real.sq_sqrt hp.le).symm
  have hu : IsUnit (whitening A) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
      (show IsUnit (whitening A * castM A * (whitening A)ᵀ) by rw [hw]; exact isUnit_one))
  refine ⟨hw,(inv_eq_right_inv ?_).symm⟩
  apply hu.mul_right_inj.mp
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hw,Matrix.one_mul,Matrix.mul_one]

def coeff (G : Graph (n+1) m) (q : Weights m) (e : Fin m) (i : Fin n) : ℚ :=
  Elimination.row (rationalS G q) i ⬝ᵥ edge G ℚ e

def approx (G : Graph (n+1) m) (b bits : ℕ) (e : Fin m) (i : Fin n) : ℚ :=
  let q := weights G b
  coordinate (coeff G q e i) (q e / pivot (rationalS G q) i) bits

theorem coord_eq (q : Weights m) (h : (rationalS G q).PosDef)
    (e : Fin m) (i : Fin n) :
    vectors G (lift q) (whitening (rationalS G q)) e i =
      (coeff G q e i : ℝ) * Real.sqrt ((q e / pivot (rationalS G q) i : ℚ) : ℝ) := by
  have hcast : (coeff G q e i : ℝ) =
      (castM (factor (rationalS G q)) *ᵥ edge G ℝ e) i := by
    simp only [coeff,castM,factor,mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul,
      cast_edge,Matrix.map_apply,of_apply]
  rw [vectors,whitening,← mulVec_mulVec,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,
    hcast,Rat.cast_div,Real.sqrt_div' _ (show 0 ≤ (pivot (rationalS G q) i : ℝ) by exact_mod_cast (pivot_pos _ h i).le)]
  unfold lift
  ring

/-- The same exact frame works for every bit request. Each approximation
uses the rational rescaling loop, the principal systems, then bits+1
bisections for each coordinate. -/
theorem frame_precision (h : Packed G b) (hb : 1 ≤ b) :
    ∃ u : Fin m → Fin n → ℝ,
      (∑ e, vecMulVec (u e) (u e) = 1) ∧
      (∀ e, u e ⬝ᵥ u e ≤ (1 + 1 / (b:ℝ)) / b) ∧ InternalRank G u ∧
      (∀ e i, Radical (u e i)) ∧
      ∀ bits e i, |(approx G b bits e i : ℝ) - u e i| ≤ (1/2:ℝ)^bits := by
  obtain ⟨hw,hs,_⟩ := weights_spec h hb
  let q := weights G b
  let A := rationalS G q
  have hp : A.PosDef := Elimination.pos _ (by rw [cast_S]; exact positive h hb hw)
  obtain ⟨hW,hW'⟩ := whitening_eq hp
  rw [show castM A = S G (lift q) from cast_S G q] at hW hW'
  let u := vectors G (lift q) (whitening A)
  have hle (e) : u e ⬝ᵥ u e ≤ (1 + 1 / (b:ℝ)) / b := by
    unfold u; rw [vector_length hw hW']
    exact hs e
  refine ⟨u,frame_matrix hw hW,hle,partition_rank G _ _,?_,?_⟩
  · intro e i
    refine ⟨coeff G q e i,q e / pivot A i,?_,coord_eq q hp e i⟩
    rw [Rat.cast_div]
    exact div_nonneg (hw e).le (by exact_mod_cast (pivot_pos A hp i).le)
  intro bits e i
  have hq : 0 < (q e:ℝ) := hw e
  have hd : 0 < (pivot A i:ℝ) := by exact_mod_cast pivot_pos A hp i
  have hu : u e i ^ 2 ≤ 4 := by
    have hi : u e i ^ 2 ≤ u e ⬝ᵥ u e := by
      rw [sq]
      exact single_le_sum (f := fun j => u e j * u e j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
    have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
    have ht := div_le_self (show (0:ℝ) ≤ 1 + 1/b by positivity) hb'
    linarith only [hi,hle e,ht,div_le_self (show (0:ℝ) ≤ 1 by norm_num) hb']
  have he : u e i = _ := coord_eq q hp e i
  rw [he] at hu ⊢
  exact coordinate_error (by rw [Rat.cast_div]; exact div_nonneg hq.le hd.le) hu bits

end ThinTrees.Frame
