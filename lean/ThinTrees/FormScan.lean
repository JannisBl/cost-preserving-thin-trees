module

public import ThinTrees.FormTests

@[expose] public section

/-! # A refinement decision based only on the finite tests

Pass certificates quantify over all cuts. We derive them from the scans
on the selected classes and never use such quantifiers as a stopping
test. Even when a class admits a different certificate, a split from its
scheduled programs is a valid reason to restart.
-/

noncomputable section
namespace ThinTrees.Refined
open Form Finset
open scoped Classical

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {C K : ℝ} (A : Refined T)

def NeedsSplit (C : ℝ) (Q : Blocks A.pool) : Prop := by
  classical
  exact Triangle (totalTest Q) (eps T) ∧
    ∃ (F : Batch A.pool Q C) (j : Fin F.count), A.SplitBy (F.items j).geom.selection

variable (tests : Site.Demand.AllTests t) (ht : 200 * (tau t : ℝ) ≤ t)
    (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t)

include tests ht hk in
theorem scan {Q : Blocks A.pool} (F : Batch A.pool Q C) :
    (∃ j, A.SplitBy (F.items j).geom.selection) ∨ F.Passed := by
  classical
  have visit (j : Fin F.count) :
      A.SplitBy (F.items j).geom.selection ∨ (F.items j).Passed := by
    let D := F.items j
    have ok := A.runBalls_spec D.M D.marks D.load D.k D.geom ht hk
    cases h : A.runBalls D.M.d with
    | some v =>
      rw [h] at ok
      exact Or.inl ⟨v.2.2.1,_,_,.inl ok.1,ok.2⟩
    | none =>
      rw [h] at ok
      rcases A.check_pairs D.geom.selection tests D.marks D.load D.k ht with split|⟨_,pass⟩
      · exact Or.inl split
      exact Or.inr ⟨pass,ok⟩
  suffices h : ∀ L : List (Fin F.count),
      (∃ j, A.SplitBy (F.items j).geom.selection) ∨ ∀ j ∈ L, (F.items j).Passed by
    exact (h (List.finRange F.count)).imp_right (fun ok j => ok j (List.mem_finRange j))
  intro L
  induction L with
  | nil => exact .inr (by simp)
  | cons i tail ih =>
    rcases visit i with split|good
    · exact .inl ⟨i,split⟩
    exact ih.imp_right (fun ok => List.forall_mem_cons.mpr ⟨good,ok⟩)

include tests ht hk in
theorem scheduled_trial (hn : 0 < n) (hs : Small t C K)
    (hK : 0 ≤ K) (hm : MarkedEstimate K) (hc : Centers C) :
    Trial (record A.pool) (gamma t) (allowance t) (margin n) (budget T)
      A.pool.group ground T.load (A.NeedsSplit C) := by
  have hcap := cap_nn A.pool hn hs.pos
  intro Q hQ
  have ha : A.NeedsSplit C Q ∨ ∃ L, Answer A.pool Q L := by
    by_cases h : Triangle (totalTest Q) (eps T)
    · obtain ⟨F⟩ := hc A.pool hn hs.pos Q hQ h
      rcases A.scan tests ht hk F with split|ok
      · exact .inl ⟨h,F,split⟩
      exact .inr (metric_answer hn hQ F ok hs hK hm)
    exact .inr (triangle_answer hn hs.pos hQ h)
  rcases ha with hbad|⟨L,hl⟩
  · exact .inl hbad
  right
  obtain ⟨p,hdiscrete,h0,hb,hbudget,hp⟩ :=
    choose_deficit A.pool (price (record A.pool) (gamma t) Q) (Nat.cast_nonneg (allowance t))
  have hrat (e : A.pool.Edge) : Form.Clears 1 (p e) := by
    rcases hdiscrete e with h | h
    · rw [h]; exact Form.Clears.zero 1
    rw [h]; exact Form.Clears.nat _ _
  refine ⟨L,p,⟨hl.grid,hrat,hl.symm,h0,hbudget,hl.cuts,
    response_norm A.pool (Nat.cast_nonneg _) (Nat.cast_nonneg _) hcap hl.symm h0 hb hl.entries
      (budget_pos T) (budget_bound A.pool hn hs.pos)⟩,?_⟩
  exact hp.symm ▸ hl.gain

end ThinTrees.Refined
