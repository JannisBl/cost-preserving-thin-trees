module

public import ThinTrees.MidpointDeletion
public import ThinTrees.Deletion

@[expose] public section

/-! # Terminal estimate on the original symbol labels

Apply the complete-assignment assertion of Lemma 3.2 on the active list,
undo prize normalization, and extend the witness of the deletion program
by zeros. Each triangle multiplier is pushed to its three original positions.
-/

noncomputable section
namespace ThinTrees.Midpoint.Program

open SDP

variable {m : ℕ} {O : Finset (Fin m)} {G B : Type*}

private abbrev Pos (O : Finset (Fin m)) := ↥O × Bool
private abbrev Tri (O : Finset (Fin m)) := Pos O × Pos O × Pos O

private def castPos (i : Pos O) : Ends m := (i.1.val, i.2)
private def castTri (t : Tri O) : Triple m :=
  (castPos t.1, castPos t.2.1, castPos t.2.2)

private def liftTri (α : Alphas (Pos O)) (s : Triple m) : ℝ :=
  ∑ t, if castTri t = s then α t else 0

private theorem liftTri_test (α : Alphas (Pos O)) (x : Ends m → ℝ) :
    (∑ t, liftTri α t * triangleEnergy x t) =
      ∑ t, α t * test (x ∘ castPos) (triangle t) := by
  simp only [liftTri, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (castTri t)]
  · simp [triangleEnergy, castTri, triangle]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

def extendDeletion (d : ↥O → ℝ) : EdgeVec m :=
  fun e => if he : e ∈ O then d ⟨e, he⟩ else 0

private theorem sum_active (f : Fin m → ℝ) (hf : ∀ e ∉ O, f e = 0) :
    (∑ e, f e) = ∑ e : ↥O, f e.val :=
  (Finset.sum_subset (Finset.subset_univ O) (fun e _ => hf e)).symm.trans
    (Finset.sum_attach O f).symm

private theorem active_incidence (x : Ends m → ℝ) :
    symbolEnergy (incidence O) x =
      ∑ e : ↥O, (x (e.val,false) - x (e.val,true)) ^ 2 := by
  unfold symbolEnergy
  rw [sum_active (O := O) _ (by intro e he; simp [incidence, he])]
  simp [incidence]

private theorem active_retained (x : Ends m → ℝ) (R : Finset (Fin m))
    (hr : R ⊆ O) (d : ↥O → ℝ) :
    symbolEnergy (incidence R - extendDeletion d) x =
      ∑ e : ↥O, (selected (signs O R) e - d e) *
        (x (e.val,false) - x (e.val,true)) ^ 2 := by
  unfold symbolEnergy
  rw [sum_active (O := O) _ (by
    intro e he
    have hr' : e ∉ R := fun h => he (hr h)
    simp [incidence, extendDeletion, he, hr'])]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.val ∈ R <;> norm_num [incidence, extendDeletion, selected, signs, he]

variable (P : Program (↥O × Bool) ↥O G B)

/-- Undo the normalization and lift the actual deletion supplied by any
solver on the active list, preserving the same y coordinates. -/
theorem terminal_lift (p : EdgeVec m) (hp : 0 < cost p (incidence O))
    (hnorm : ∀ e : ↥O, P.p e = p e.val / cost p (incidence O))
    (hl : ∀ e, P.left e = (e,false)) (hr : ∀ e, P.right e = (e,true))
    (l : List (Ends m))
    (henergy : ∀ x : Ends m → ℝ, (∑ ij ∈ P.path,
      (x (ij.1.1.val,ij.1.2) - x (ij.2.1.val,ij.2.2)) ^ 2) = pathEnergy x l)
    (R : Finset (Fin m)) (hrsub : R ⊆ O)
    (d : ↥O → ℝ) (α : Alphas (↥O × Bool)) (hd : 0 ≤ d) (hdw : d ≤ selected (signs O R))
    (ha : 0 ≤ α) (hq : primalSlack P (selected (signs O R)) d α ∈ cone (↥O × Bool))
    (hbill : bill P.p d ≤ P.value (signs O R) ∅ + P.ε ^ 2 / 4) :
    DeletionFeasible O R l P.ε P.C (extendDeletion d) ∧
      cost p (extendDeletion d) ≤ cost p (incidence O) * (P.costScore ∅ R + P.ε ^ 2 / 4) := by
  refine ⟨⟨?_, ?_, liftTri α, ?_, ?_⟩, ?_⟩
  · intro e
    unfold extendDeletion
    split
    · exact hd _
    · exact le_rfl
  · intro e
    unfold extendDeletion
    split
    · rename_i he
      have h := hdw ⟨e,he⟩
      by_cases hem : e ∈ R <;> norm_num [selected, signs, incidence, hem] at h ⊢ <;> exact h
    · simp [incidence]; split <;> norm_num
  · intro t
    exact Finset.sum_nonneg (fun i _ => by split; exact ha i; exact le_rfl)
  · intro x
    have h := hq (x ∘ castPos)
    rw [active_incidence, active_retained x R hrsub d, liftTri_test, ← henergy]
    simp only [primalSlack, map_add, map_sub, map_smul, map_sum, smul_eq_mul, hl, hr,
      test_pair, Function.comp_apply, castPos] at h
    linarith only [h]
  · have hcost : cost p (extendDeletion d) = cost p (incidence O) * bill P.p d := by
      unfold cost
      rw [sum_active (O := O) _ (by intro e he; simp [extendDeletion, he])]
      unfold bill
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [hnorm]
      simp only [extendDeletion, e.property, dite_true]
      change p e.val * d e = cost p (incidence O) * _
      rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    have hf : free O ∅ = ∅ := by ext; simp [free]
    rw [hcost, costScore, hf]
    exact mul_le_mul_of_nonneg_left hbill hp.le

/-- The feasible additive deletion estimate appearing in `Estimates.terminal`.
All cuts share the witness provided here. -/
theorem terminal (ho : O.Nonempty) (p : EdgeVec m) (hp : 0 < cost p (incidence O))
    (hnorm : ∀ e : ↥O, P.p e = p e.val / cost p (incidence O))
    (hunit : ∑ e, P.p e = 1) (hc : 1 ≤ P.C)
    (hl : ∀ e, P.left e = (e,false)) (hr : ∀ e, P.right e = (e,true))
    (l : List (Ends m))
    (henergy : ∀ x : Ends m → ℝ, (∑ ij ∈ P.path,
      (x (ij.1.1.val,ij.1.2) - x (ij.2.1.val,ij.2.2)) ^ 2) = pathEnergy x l)
    (hpath : ∀ M : Matrix (↥O × Bool) (↥O × Bool) ℝ, Semi M →
      ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2)
    (R : Finset (Fin m)) (hrsub : R ⊆ O) :
    ∃ d, DeletionFeasible O R l P.ε P.C d ∧
      cost p d ≤ cost p (incidence O) * (P.costScore ∅ R + P.ε ^ 2 / 4) := by
  have : Nonempty ↥O := ho.to_subtype
  have hs (e : ↥O) : signs O R e = 1 ∨ signs O R e = -1 := by
    unfold signs
    split <;> simp
  have he := P.eps_pos
  obtain ⟨d,α,hd,hdw,ha,hq,hbill⟩ := P.deletion_approx (signs O R) hs hunit hc hpath
    (P.ε ^ 2 / 4) (by positivity)
  exact ⟨extendDeletion d,
    P.terminal_lift p hp hnorm hl hr l henergy R hrsub d α hd hdw ha hq hbill⟩

end ThinTrees.Midpoint.Program
