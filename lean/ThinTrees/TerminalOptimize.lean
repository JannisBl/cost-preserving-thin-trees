module

public import ThinTrees.TerminalChart

@[expose] public section

/-! Weak minimization with the rational ellipsoid. At an infeasible
center the separation routine supplies the next normal. At a feasible
center record the cost and use the objective as the normal. A ball of
near-optimal points forces at least one feasible query of no higher cost. -/

noncomputable section
namespace ThinTrees.Midpoint.SDP.Ellipsoid
open Matrix SmoothedSDP.Ellipsoid

section Minimize
variable {I : Type} [Fintype I] [DecidableEq I]
  (o : Threshold.Oracle I) (p : I → ℚ)

def direction (x : I → ℚ) : I → ℚ := (o x).getD p

/-- Keep the cheaper accepted center, with ties broken by scan order. -/
def best (start : I → ℚ) : List (I → ℚ) → I → ℚ
  | [] => start
  | x :: xs =>
    let y := best start xs
    if (o x).isNone && decide (p ⬝ᵥ x < p ⬝ᵥ y) then x else y

omit [DecidableEq I] in
theorem best_spec (start : I → ℚ) (xs : List (I → ℚ)) :
    (best o p start xs = start ∨ o (best o p start xs) = none) ∧
    ∀ x ∈ xs, o x = none → p ⬝ᵥ best o p start xs ≤ p ⬝ᵥ x := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    simp only [best,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq]
    split
    · rename_i h
      refine ⟨.inr h.1, ?_⟩
      intro y hy ha
      rcases List.mem_cons.mp hy with rfl|hmem
      · exact le_rfl
      exact h.2.le.trans (ih.2 _ hmem ha)
    · rename_i h
      refine ⟨ih.1, ?_⟩
      intro y hy ha
      rcases List.mem_cons.mp hy with rfl|hmem
      · exact le_of_not_gt fun hlt => h ⟨ha,hlt⟩
      exact ih.2 _ hmem ha

def minimize (B : ℕ) (start : I → ℚ) :=
  best o p start (List.ofFn (queries B (direction o p)))

omit [DecidableEq I] in
lemma embed_cost (x : I → ℚ) : ((p ⬝ᵥ x : ℚ):ℝ) = embed p ⬝ᵥ embed x := by
  simp [dotProduct,embed]

theorem minimize_spec [Nonempty I] (B : ℕ) (start : I → ℚ) (S : (I → ℝ) → Prop)
    (hs : S (embed start))
    (ho : ∀ x, match o x with
      | none => S (embed x)
      | some v => ∀ w, S w → embed v ⬝ᵥ (w - embed x) < 0) :
    S (embed (minimize o p B start)) ∧
    ∀ (t : ℝ) (z : I → ℝ), z ⬝ᵥ z ≤ ((2:ℝ)^B)^2 →
      (∀ w, (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^B)⁻¹)^2 → S w ∧ embed p ⬝ᵥ w ≤ t) →
        embed p ⬝ᵥ embed (minimize o p B start) ≤ t := by
  let L := List.ofFn (queries B (direction o p))
  have hbest := best_spec o p start L
  constructor
  · rcases hbest.1 with h|h
    · change S (embed (best o p start L))
      rwa [h]
    specialize ho (best o p start L)
    rw [h] at ho
    exact ho
  intro t z hz hball
  obtain ⟨i,w,hw,hin⟩ := covers B (direction o p) z hz
  obtain ⟨hfeas,hval⟩ := hball w hw
  let x := queries B (direction o p) i
  change 0 ≤ embed (direction o p x) ⬝ᵥ (w - embed x) at hin
  have h := ho x
  unfold direction at hin
  cases he : o x with
  | some v =>
    rw [he] at h hin
    exact (hin.not_gt (h w hfeas)).elim
  | none =>
    rw [he,Option.getD_none,dotProduct_sub] at hin
    have hx : x ∈ L := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hle := Rat.cast_le (K := ℝ) |>.mpr (hbest.2 x hx he)
    rw [embed_cost,embed_cost] at hle
    exact hle.trans ((sub_nonneg.mp hin).trans hval)

end Minimize
end ThinTrees.Midpoint.SDP.Ellipsoid
