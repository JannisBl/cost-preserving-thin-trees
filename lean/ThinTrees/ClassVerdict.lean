module

public import ThinTrees.SiteVerdict

@[expose] public section

/-! # An ordered scan of the chosen matching of each color and of attained balls -/

noncomputable section
namespace ThinTrees.Refined
open Form Finset
open scoped Classical

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} {R : Panel A.pool} {I : Type} [Fintype I] [DecidableEq I]
  {M : Marked.Instance I (Fin A.q) (Vertex n)}

omit [Fintype I] [DecidableEq I] in
theorem Uses.inequality {i : Fin A.q} {S : Finset I} {g : I → I}
    {D : Site.Demand (A.site i) S.card} (h : A.Uses M i S g D)
    (hk : M.κ = (kappa t:ℝ)) (hc : D.Certificate G t) (s : Vertex n → Bool) :
    M.coefficient S.card * (∑ j ∈ S, if M.opp s j (g j) then (1:ℝ) else 0) ≤
      (A.site i).crossings s + 5 * (A.site i).branchCost s t := by
  obtain ⟨f,he⟩ := h
  let index := fun j => (f j).val
  have hop (j) : M.opp s (index j) (g (index j)) ↔ D.opposite G s j := by
    have hx := he (j,true)
    have hy := he (j,false)
    simp only [Bool.false_eq_true,ite_false,ite_true] at hx hy
    simp only [Marked.Instance.opp,Site.Demand.opposite,index]
    grind
  have hsum : (∑ j ∈ S, if M.opp s j (g j) then (1:ℝ) else 0) =
      ((D.separated G s).card : ℝ) := by
    let w := fun j ↦ if M.opp s j (g j) then (1:ℝ) else 0
    calc
      _ = ∑ j, w (index j) := by
        rw [show ∑ j, w (index j) = ∑ j : S, w j.val from f.sum_comp (fun j ↦ w j.val)]
        exact (sum_attach S w).symm
      _ = _ := by
        simp only [w,hop,sum_boole]
        rfl
  rw [hsum,Marked.Instance.coefficient,hk]
  exact hc s

def rationalShores (A : Refined T) (d : Vertex n → Vertex n → ℚ) (j : A.BallJob) :=
  let s := fun v => decide (d j.1 v ≤ d j.1 j.2.1)
  let P := A.site j.2.2.1
  (P.pureSites s j.2.2.2,P.pureSites s (!j.2.2.2))

def ballsQ (A : Refined T) (d : Vertex n → Vertex n → ℚ) :=
  List.find? (fun j : A.BallJob =>
    checkShores (A.site j.2.2.1) t (A.rationalShores d j).1 (A.rationalShores d j).2)
    (univ : Finset A.BallJob).toList

theorem ballsQ_eq (A : Refined T) {d : Vertex n → Vertex n → ℚ} {d' : Vertex n → Vertex n → ℝ}
    (he : ∀ i j, (d i j:ℝ) = d' i j) : A.ballsQ d = A.runBalls d' := by
  have h (j) : A.rationalShores d j = A.shores d' j := by
    simp [rationalShores,shores,← he]
  simp only [ballsQ,runBalls,h]

variable (lp : Site.Demand.Table.Solver) (h : Gate t) (tails : ∀ i, Site.Tails (A.site i) t)
  (C : Class A.pool (totalTest (asBlocks R)) (eps T) (Form.Prices.w (asBlocks R)))

abbrev selected := C.geom.selection
abbrev Matching := ∀ i, Site.Demand (A.site i) (C.geom.selection.S i).card

def proper (D : Matching C) := ∀ i, A.Uses C.M i (C.geom.selection.S i) (C.geom.selection.g i) (D i)

theorem all_pairs (D : Matching C) (hd : proper C D)
    (h : Gate t) (hp : ∀ i, 0 < (C.geom.selection.S i).card → (D i).Certificate G t) :
    C.geom.selection.Passes := by
  refine ⟨fun i => (A.site i).crossings,fun i s => (A.site i).branchCost s t,
    by rw [C.load]; exact A.links_sum,
    by rw [C.load]; exact fun s => A.branch_sum s h.large,?_,?_⟩
  · intro i s
    have hb : 0 ≤ (A.site i).branchCost s t := by unfold Site.branchCost; split <;> positivity
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hb)
  · intro i hi
    exact (hd i).inequality C.k (hp i (card_pos.mpr hi))

def visitClass (D : Matching C) (hd : proper C D) (d : Vertex n → Vertex n → ℚ)
    (he : ∀ i j, (d i j:ℝ) = C.M.d i j) : Verdict A C.Passed := by
  match hr : A.ballsQ d with
  | some j =>
    have hj := List.find?_some hr
    exact .split ⟨j.2.2.1,_,_,(checkShores_spec _ _ _ _).mp hj⟩
  | none =>
    have hb := A.runBalls_spec C.M C.marks C.load C.k C.geom h.large h.saving
    rw [← A.ballsQ_eq he,hr] at hb
    exact (Verdict.every (fun i => judge A lp h i (D i) (tails i))).map
      (fun hp => ⟨all_pairs C D hd h hp,hb⟩)

theorem visit_ok (D : Matching C) (hd : proper C D) (d : Vertex n → Vertex n → ℚ)
    (he : ∀ i j, (d i j:ℝ) = C.M.d i j) (hs : Site.Demand.SmallLoss t) :
    visitClass lp h tails C D hd d he ≠ .stop := by
  unfold visitClass
  split
  · simp
  exact Verdict.map_ok _ (Verdict.every_ok (fun i => judge_ok A lp h i (D i) (tails i) hs))

end ThinTrees.Refined
