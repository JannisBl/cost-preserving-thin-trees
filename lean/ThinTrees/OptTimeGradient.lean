module

public import ThinTrees.OptTimeMin

@[expose] public section

/-! # Bit bounds for the separating directions of the entropy test

Cramer's rule needs two determinants of the same dimension for each
coefficient. The denominator determinant can be shared by all entries.
No evaluation of a logarithm occurs in the separating direction.
-/

noncomputable section
namespace ThinTrees.Optimization
open Matrix

variable {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι] {b : ℕ}
  {K : Matrix (E × Bool) (E × Bool) ℚ}

def directionBits (m b : ℕ) := 16 + (principalBits m b + principalBits m b) + (2+b)

theorem direction_poly {m b : ℕ → ℕ} (hm : Time.Poly m) (hb : Time.Poly b) :
    Time.Poly (fun n => directionBits (m n) (b n)) :=
  ((Time.Poly.const 16).add ((principal_poly hm hb).add (principal_poly hm hb))).add
    ((Time.Poly.const 2).add hb)

theorem inverse_bits (hk : ∀ i j, Bits b (K i j)) (hps : (realMatrix K).PosSemidef)
    (r : ι → E × Bool) (hn : Fintype.card ι ≤ Fintype.card E * 2) (i j : ι) :
    let D := principalBits (Fintype.card E) b
    ∃ v : ℚ, Bits (D+D) v ∧ (v:ℝ) = (1 + (realMatrix K).submatrix r r)⁻¹ i j := by
  intro D
  let A := 1 + K.submatrix r r
  let B := A.updateCol i (Pi.single j 1)
  let X := 1 + (realMatrix K).submatrix r r
  have he : A.map (fun q => (q:ℝ)) = X := by
    ext i j
    simp [A,X,realMatrix,Matrix.map_apply,Matrix.one_apply]
    split <;> simp
  have hf : B.map (fun q => (q:ℝ)) = X.updateCol i (Pi.single j 1) := by
    rw [← he]
    ext k l
    by_cases hl : l = i
    · subst l
      by_cases h : k = j <;> simp [B,h]
    simp [B,hl]
  have ha (k l) : Bits (b+1) (A k l) := by
    unfold A
    rw [Matrix.add_apply,Matrix.one_apply]
    have h : Bits 0 (if k = l then 1 else 0) := by split <;> unfold Bits <;> decide
    simpa using h.add (hk (r k) (r l))
  have hb (k l) : Bits (b+1) (B k l) := by
    by_cases hl : l = i
    · subst l
      have ht : Bits 0 ((Pi.single j (1:ℚ) : ι → ℚ) k) := by
        rw [Pi.single_apply]
        split <;> unfold Bits <;> decide
      simpa [B] using ht.mono (Nat.zero_le (b+1))
    simpa [B,hl] using ha k l
  have hda : Bits D A.det := (det_bits ha).mono (detBits_mono hn le_rfl)
  have hdb : Bits D B.det := (det_bits hb).mono (detBits_mono hn le_rfl)
  have hp : X.PosDef := PosDef.one.add_posSemidef (hps.submatrix r)
  have ht := congrFun (det_smul_inv_mulVec_eq_cramer X (Pi.single j 1)
    (isUnit_iff_ne_zero.mpr hp.det_pos.ne')) i
  rw [mulVec_single_one,Pi.smul_apply,Matrix.col_apply,smul_eq_mul,cramer_apply] at ht
  refine ⟨B.det / A.det,hdb.div hda,?_⟩
  rw [Rat.cast_div,Rat.cast_det,Rat.cast_det,hf,he,← ht,mul_div_cancel_left₀ _ hp.det_pos.ne']

end ThinTrees.Optimization

namespace ThinTrees.Midpoint.Program
open Optimization Matrix Finset

variable {E G B : Type} [Fintype E] [DecidableEq E]
  {P : Program (E × Bool) E G B} {X : Point (E × Bool) E G B}
  {K : Matrix (E × Bool) (E × Bool) ℚ} {z : E → ℚ} {b : ℕ}

theorem entropyPlane_bits (P : Program (E × Bool) E G B) (U F : Finset E) (j : B)
    (hK : X.K j = realMatrix K) (hz : X.z j = fun e => (z e:ℝ))
    (hk : ∀ i k, Bits b (K i k)) (hz' : ∀ e, Bits b (z e)) (hps : (X.K j).PosSemidef) :
    let D := directionBits (Fintype.card E) b
    let r := P.endpoints F
    ∃ (a : Matrix (↥F × Bool) (↥F × Bool) ℚ) (c : E → ℚ),
      (∀ i k, Bits D (a i k)) ∧ (∀ e, Bits D (c e)) ∧
      ∀ Y, P.entropyPlane U X j F Y =
        (∑ i, ∑ k, (a i k:ℝ) * Y.K j (r k) (r i)) - ∑ e ∈ F ∩ U, (c e:ℝ) * Y.z j e := by
  intro D r
  rw [hK] at hps
  have hn : Fintype.card (↥F × Bool) ≤ Fintype.card E * 2 := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  choose v hv he using inverse_bits hk hps r hn
  let a := Matrix.of (fun i k => 16 * v i k)
  have h16 : Bits 16 16 := by simpa using Bits.natural 16
  have h2 : Bits 2 2 := by simpa using Bits.natural 2
  refine ⟨a,fun e => 2*z e,fun i k => (h16.mul (hv i k)).mono ?_,
    fun e => (h2.mul (hz' e)).mono ?_,?_⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _
  intro Y
  simp only [entropyPlane,hK,hz,a,Matrix.of_apply,Matrix.trace,diag_apply,Matrix.mul_apply,
    Matrix.submatrix_apply,Finset.mul_sum,Rat.cast_mul,Rat.cast_ofNat,he,mul_assoc,r]

end ThinTrees.Midpoint.Program
