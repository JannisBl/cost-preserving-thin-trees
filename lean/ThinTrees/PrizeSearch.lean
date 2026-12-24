module

public import ThinTrees.PrizeGrid

@[expose] public section

/-! # Trying powers of two and maximizing the prize as a fallback -/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch Finset
variable {m : ℕ} {B : Set (Label m)} {oracle : Label m → Bool}

def bestRemaining (p : QVector m) (S : Label m) (h : S.Nonempty) : Fin m :=
  (S.filter (fun i => p i = S.sup' h p)).min' (by
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' h p
    exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩)

lemma bestRemaining_eq (p : QVector m) (S : Label m) (h : S.Nonempty) :
    bestRemaining p S h = Greedy.first (real p) S h := by
  have hv : S.sup' h (real p) = ((S.sup' h p:ℚ) : ℝ) := by
    apply le_antisymm
    · exact Finset.sup'_le h _ (fun i hi => Rat.cast_le.mpr (le_sup' p hi))
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' h p
    rw [he]
    exact le_sup' (real p) hi
  have he : S.filter (fun i => p i = S.sup' h p) =
      S.filter (fun i => real p i = S.sup' h (real p)) := by
    ext i
    simp [hv,real]
  unfold bestRemaining Greedy.first
  congr 1

def greedyPlan (p : QVector m) : ℕ → Label m → Label m → IndependencePlan m (Label m)
  | 0, _, I => .done I
  | k+1, S, I =>
    if h : S.Nonempty then
      let e := bestRemaining p S h
      .ask (insert e I) fun b => greedyPlan p k (S.erase e) (if b then insert e I else I)
    else .done I

theorem greedyPlan_spec (ht : Correct B oracle) (p : QVector m) (k : ℕ) (S I : Label m) :
    (greedyPlan p k S I).cost oracle ≤ k ∧
      (greedyPlan p k S I).run oracle = Greedy.run B (real p) k S I := by
  induction k generalizing S I with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ k ih =>
    rw [greedyPlan,Greedy.run]
    by_cases h : S.Nonempty
    · let e := Greedy.first (real p) S h
      have he : (if oracle (insert e I) then insert e I else I) = Greedy.pick B I e := by
        unfold Greedy.pick
        split
        · exact (ite_eq_left ((ht _).mp ‹_›)).symm
        · exact (ite_eq_right (mt (ht _).mpr ‹_›)).symm
      obtain ⟨hc,hr⟩ := ih (S.erase e) (Greedy.pick B I e)
      simp only [dite_eq_left h,Plan.cost,Plan.run,bestRemaining_eq]
      change (greedyPlan p k (S.erase e) _).cost oracle + 1 ≤ k+1 ∧
        (greedyPlan p k (S.erase e) _).run oracle = _
      rw [he]
      exact ⟨Nat.add_le_add_right hc 1,hr⟩
    simp [h,Plan.cost,Plan.run]

def accepts (p d : QVector m) (η : ℚ) (T : Label m) : Bool :=
  decide ((1-η)*value p d ≤ ∑ i ∈ T, p i)

theorem accepts_iff (p d : QVector m) (η : ℚ) (T : Label m) :
    accepts p d η T = true ↔
      (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence T) := by
  rw [accepts,decide_eq_true_eq,← value_cast,cost_incidence]
  unfold real
  norm_cast

def search (trial : ℕ → IndependencePlan m (Label m)) (pass : Label m → Bool)
    (fallback : IndependencePlan m (Label m)) :
    ℕ → ℕ → IndependencePlan m (Label m)
  | _, 0 => fallback
  | i, j+1 => (trial i).bind fun T =>
    if pass T then .done T else search trial pass fallback (i+1) j

theorem search_spec (trial : ℕ → IndependencePlan m (Label m)) (pass : Label m → Bool)
    (fallback : IndependencePlan m (Label m)) {b : ℕ}
    (ht : ∀ i, (trial i).cost oracle ≤ b) (i j : ℕ) :
    let result := search trial pass fallback i j
    result.cost oracle ≤ j*b + fallback.cost oracle ∧
    result.run oracle =
      match firstHit (fun r => pass ((trial r).run oracle)) i j with
      | none => fallback.run oracle
      | some r => (trial r).run oracle := by
  induction j generalizing i with
  | zero => simp [search,firstHit]
  | succ j ih =>
    simp only [search,Plan.cost_bind,Plan.run_bind,firstHit]
    rw [Nat.succ_mul,add_comm (j*b),add_assoc]
    by_cases hh : pass ((trial i).run oracle) = true
    · simp only [ite_eq_left hh,Plan.cost,Plan.run,add_zero]
      exact ⟨(ht i).trans (Nat.le_add_right _ _),trivial⟩
    simp only [ite_eq_right hh]
    exact ⟨add_le_add (ht i) (ih (i+1)).1,(ih (i+1)).2⟩

end ThinTrees.PrizeAlgorithm
