module

public import ThinTrees.LogSeries
public import ThinTrees.Separation

@[expose] public section

/-! # Rational input to integer submodular minimization (Lemma 3.6) -/

noncomputable section
namespace ThinTrees.Optimization
open Matrix Finset

variable {E : Type*} [DecidableEq E] (K : Matrix (E × Bool) (E × Bool) ℚ)
  (z : E → ℚ) (U F : Finset E) (h : ℚ)

def principal : ℚ :=
  let S := F ×ˢ (univ : Finset Bool)
  ((1+K).submatrix (fun i : ↥S => i.val) (fun i : ↥S => i.val)).det

def realMatrix := K.map (fun a => (a:ℝ))

theorem principal_cast :
    (principal K F : ℝ) =
      (Schur.block (1 + realMatrix K) (F ×ˢ (univ : Finset Bool))).det := by
  unfold principal
  rw [Rat.cast_det]
  congr 1
  ext i j
  change ((1 + K) i.val j.val : ℚ) = (1 + realMatrix K) i.val j.val
  simp [realMatrix, Matrix.one_apply, Matrix.map_apply]
  split <;> simp

theorem principal_pos (hk : (realMatrix K).PosSemidef) : 0 < principal K F := by
  have hp := (Schur.block_pos (1+realMatrix K) (F ×ˢ (univ : Finset Bool))
    (PosDef.one.add_posSemidef hk)).det_pos
  rw [← principal_cast] at hp
  exact_mod_cast hp

def integerScore (F : Finset E) : ℤ :=
  round ((16 * approxLog (principal K F) h - ∑ e ∈ F ∩ U, (z e)^2) / h)

theorem empty_score :
    integerScore K z U h ∅ = 0 := by
  have hp : principal K ∅ = 1 := by
    unfold principal
    dsimp only
    let : IsEmpty ↥((∅ : Finset E) ×ˢ (univ : Finset Bool)) := ⟨by rintro ⟨i,hi⟩; simp at hi⟩
    apply det_isEmpty
  rw [integerScore,hp]
  simp [approxLog,series]

theorem score_accuracy (hk : (realMatrix K).PosSemidef) (hh : 0 < h) :
    WithError (Schur.slack (realMatrix K) (fun e => z e) U) (integerScore K z U h) h := by
  intro X
  let q := (16 * approxLog (principal K X) h - ∑ e ∈ X ∩ U, (z e)^2) / h
  have h0 : 0 < (h:ℝ) := by exact_mod_cast hh
  have hl := approxLog_error (principal_pos K X hk) hh
  have hr : |(q:ℝ) - (round q : ℝ)| ≤ 1/2 := by
    have ha := (Rat.cast_le (K := ℝ)).mpr (abs_sub_round q)
    simpa using ha
  have he : (h:ℝ) * (q:ℝ) = 16 * (approxLog (principal K X) h : ℝ) -
      ∑ e ∈ X ∩ U, (z e : ℝ)^2 := by
    unfold q
    push_cast
    field_simp
  rw [Schur.slack, Schur.logdet, ← principal_cast,abs_le]
  change -(h:ℝ) ≤ (h:ℝ) * (round q : ℝ) - _ ∧ (h:ℝ) * (round q : ℝ) - _ ≤ _
  constructor <;> linarith only [he,h0,(abs_le.mp hl).1,(abs_le.mp hl).2,
    mul_le_mul_of_nonneg_left (abs_le.mp hr).1 h0.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hr).2 h0.le]

variable [Fintype E]

/-- The exact integer objective is passed to the submodular minimizer.
The test at its answer uses only rational operations. -/
theorem rational_query (hk : (realMatrix K).PosSemidef) {ω : ℚ} (hω : 0 < ω)
    (hdef : h = ω / (16 * ((Fintype.card E : ℚ) + 1)^2)) :
    let a := integerScore K z U h
    let f := Schur.slack (realMatrix K) (fun e => z e) U
    (∀ X Y, rounded a (X ∪ Y) + rounded a (X ∩ Y) ≤ rounded a X + rounded a Y) ∧
    ∀ X, (∀ Y, rounded a X ≤ rounded a Y) →
      (h * (a X:ℚ) < -2*h → f X < 0) ∧ (-2*h ≤ h * (a X:ℚ) → ∀ Y, -(ω:ℝ) ≤ f Y) := by
  intro a f
  have hh : 0 < h := by rw [hdef]; positivity
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have he : (ω:ℝ) = 16 * ((Fintype.card E : ℝ)+1)^2 * h := by
    rw [hdef]
    push_cast
    field_simp
  have ha := score_accuracy K z U h hk hh
  refine ⟨integer_entropy hk (fun e => z e) U hp ha,?_⟩
  intro X hX
  obtain ⟨no,yes⟩ := separation hp he ha X hX
  exact ⟨fun hb => no (by exact_mod_cast hb),fun hb => yes (by exact_mod_cast hb)⟩

end ThinTrees.Optimization
