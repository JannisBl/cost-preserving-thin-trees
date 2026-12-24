module

public import ThinTrees.RuntimeDeletionRadius

@[expose] public section

/-! # Rational conditional scores for the center permutation -/

namespace ThinTrees.Runtime.Deletion.Round
open Site Site.Demand

def active (C : List ℕ) (r : ℚ) (w : ℕ → Window) :=
  C.filter fun c => decide ((w c).1 ≤ r)

def fee (r : ℚ) (z : ℕ) (w : ℕ → Window) (c : ℕ) :=
  if (w c).2.1 ≤ r ∧ r ≤ (w c).2.2 then z else 0

def contribution (C S : List ℕ) (r : ℚ) (z : ℕ) (w : ℕ → Window) (a : ℕ) : ℚ :=
  let l := active C r w
  let f := fun c => (fee r z w c:ℚ)
  if l.all (removed S) then
    if removed l a then f a else (l.map f).sum / (l.length:ℚ)
  else 0

def score (y : Data) (r : ℚ) (S : List ℕ) (a : ℕ) : ℚ :=
  ((edges y).map fun e => contribution (centers y) S r 1 (edge y e) a).sum +
    ((survivors y).map fun i => contribution (centers y) S r y.1.2.1 (site y i) a).sum

variable {d : ℕ}

@[simp] theorem removed_ids (S : Finset (Fin d)) (i : Fin d) : removed (ids S) i.val = true ↔ i ∈ S := by
  simp [removed,← Nat.pos_iff_ne_zero,List.count_pos_iff]

theorem active_spec (C : Finset (Fin d)) (r : ℚ) (w : ℕ → Window) (W : Rounding.QWindow d)
    (hw : ∀ c, w c.val = (W.start c,W.lower c,W.upper c)) :
    active (ids C) r w = ids (W.active C r) :=
  ids_filter _ _ _ (fun i => by simp [hw])

theorem contribution_spec (C S : Finset (Fin d)) (r : ℚ) (z : ℕ) (w : ℕ → Window)
    (W : Rounding.QWindow d) (hw : ∀ c, w c.val = (W.start c,W.lower c,W.upper c))
    (a : Fin d) :
    let E := W.active C r
    contribution (ids C) (ids S) r z w a.val =
      if E ⊆ S then
        if a ∈ E then (W.fee r z a:ℚ) else (∑ j ∈ E, (W.fee r z j:ℚ)) / E.card
      else 0 := by
  have hp (E : Finset (Fin d)) : (ids E).all (removed (ids S)) = true ↔ E ⊆ S := by
    simp only [ids,List.all_map,List.all_eq_true,mem_enum,Function.comp_apply]
    exact ⟨fun h i hi => (removed_ids _ _).mp (h _ hi),
      fun h i hi => (removed_ids _ _).mpr (h hi)⟩
  have hf (i : Fin d) : fee r z w i.val = W.fee r z i := by
    rw [fee,hw i]; rfl
  simp only [contribution,active_spec _ _ _ W hw,hp,removed_ids,ids_sum,hf,ids_length]

variable {n m N t : ℕ} {P : Site n m} (M : Demand P N) (A : Tails P t)
  (D : Deleted P) (v : Site.Demand.Vector P) (r : ℚ)
local notation "C" => M.centers A D
local notation "Y" => data M A D v
local notation "V" => Fin (P.rank+1)

theorem score_spec (S : Deleted P) (a : V) :
    score Y r (ids S) a.val = Greedy.score (Metric.events P D)
      (fun i => (Rounding.windows v i).active C r)
      (fun i => (Rounding.windows v i).fee r (Rounding.fees P t i)) S a := by
  rw [score,edges_spec,survivors_spec,ids_sum,ids_sum,centers_spec,Greedy.score,Finset.sum_filter,
    Metric.events,Finset.sum_disjSum]
  have ht : Y.1.2.1 = t := rfl
  rw [ht]
  exact congrArg₂ (·+·)
    (Finset.sum_congr rfl (fun e _ =>
      contribution_spec C S r 1 _ (Rounding.edge v e) (edge_spec M A D v e) a))
    (Finset.sum_congr rfl (fun i _ =>
      contribution_spec C S r t _ (Rounding.site v i) (site_spec M A D v i) a))

end ThinTrees.Runtime.Deletion.Round
