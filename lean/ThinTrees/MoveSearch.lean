module

public import ThinTrees.MoveTrial

@[expose] public section

/-! # Testing singleton and pair moves without constructing the tight chain -/

namespace ThinTrees.MoveSearch

variable {m k q : ℕ} {B : Set (Subsets m)} {O R : Subsets m} {a : Fin m → ℕ}
  {oracle : Subsets m → Bool} {minimize : MinPlan m}

/-- Ask for one more objective value at the minimizer. -/
def nonnegative (minimize : MinPlan m) : Plan (Subsets m) ℤ Bool :=
  minimize.bind fun S => .ask S (fun z => .done (decide (0 ≤ z)))

theorem objective_queries (minimize : MinPlan m) (f : Subsets m → ℤ) :
    (nonnegative minimize).cost f = minimize.cost f + 1 := by
  simp [nonnegative, Plan.cost]

/-- Replace each objective call by a greedy scan on its argument. -/
def feasible (minimize : MinPlan m) (k : ℕ) (v : Fin m → ℕ) : IndependencePlan m Bool :=
  (nonnegative minimize).translate (objective k v)

theorem feasible_spec (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hm : Minimizes minimize q (k*m)) {v : Fin m → ℕ} (hv : ∀ i, v i ≤ k) :
    ((feasible minimize k v).run oracle = true ↔ fits B k v) ∧
    (nonnegative minimize).cost (value oracle k v) ≤ q + 1 ∧
    (feasible minimize k v).cost oracle ≤ (q+1)*m := by
  let f := value oracle k v
  have hs := submodular h hb hex k v
  have hc := magnitude h hb hex hv
  have hl : (nonnegative minimize).cost f ≤ q+1 := by
    rw [objective_queries]
    exact Nat.add_le_add_right (hm.calls _ hs hc) _
  refine ⟨?_, hl, ?_⟩
  · have he : (feasible minimize k v).run oracle = true ↔ 0 ≤ f (minimize.run f) := by
      simp only [feasible, nonnegative, Plan.run_translate, Plan.run_bind, Plan.run,
        decide_eq_true_eq]
      rfl
    rw [he]
    have ht (S : Subsets m) : 0 ≤ f S ↔ (∑ i ∈ S, v i) ≤ k * baseRank B S := by
      unfold f
      rw [value_eq h hb hex, sub_nonneg, Int.ofNat_le]
    exact ⟨fun hh S => (ht S).mp (hh.trans (hm.correct f hs hc S)),
      fun hh => (ht _).mpr (hh _)⟩
  · exact (Plan.cost_translate _ _ _ _ (fun S => objective_calls k v S)).trans
      (Nat.mul_le_mul_right _ hl)

/-- Always test both transfers, including when the first fails. -/
def test (minimize : MinPlan m) (k : ℕ) (a : Fin m → ℕ) (O R : Subsets m)
    (t : Trial m) : IndependencePlan m Bool :=
  (feasible minimize (2*k) (counts a (left R t) (rest O t))).bind fun b =>
    (feasible minimize (2*k) (counts a (right R t) (rest O t))).bind fun c => .done (b && c)

def candidates (O : Subsets m) := (order O) ×ˢ (order O)

theorem candidate_count (O : Subsets m) : (candidates O).length = O.card ^ 2 := by
  simp [candidates, order, List.length_product, sq]

theorem candidate_mem {t : Trial m} : t ∈ candidates O ↔ t.1 ∈ O ∧ t.2 ∈ O := by
  rcases t with ⟨e,f⟩
  simp [candidates,order]

def scan (pass : Trial m → IndependencePlan m Bool) :
    List (Trial m) → IndependencePlan m (Option (Trial m))
  | [] => .done none
  | t::l => (pass t).bind (fun b => if b then .done (some t) else scan pass l)

def search (minimize : MinPlan m) (k : ℕ) (a : Fin m → ℕ) (O R : Subsets m) :=
  scan (test minimize k a O R) (candidates O)

private theorem scan_cost (pass : Trial m → IndependencePlan m Bool)
    (l : List (Trial m)) {C : ℕ} (hc : ∀ t ∈ l, (pass t).cost oracle ≤ C) :
    (scan pass l).cost oracle ≤ l.length * C := by
  induction l with
  | nil => simp [scan,Plan.cost]
  | cons t l ih =>
    have ht := hc t (by simp)
    have hl := ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
    rw [scan,Plan.cost_bind,List.length_cons,Nat.succ_mul]
    split
    · simp only [Plan.cost]; omega
    omega

private theorem scan_finds (pass : Trial m → IndependencePlan m Bool)
    (l : List (Trial m)) (he : ∃ t ∈ l, (pass t).run oracle = true) :
    ∃ t ∈ l, (scan pass l).run oracle = some t ∧ (pass t).run oracle = true := by
  induction l with
  | nil => simp at he
  | cons t l ih =>
    rw [scan, Plan.run_bind]
    split
    · exact ⟨t, List.mem_cons_self, rfl, ‹_›⟩
    rename_i ht
    obtain ⟨u,hu,hs⟩ := he
    have hul : u ∈ l := (List.mem_cons.mp hu).resolve_left (by rintro rfl; contradiction)
    obtain ⟨v,hv,hr,hp⟩ := ih ⟨u,hul,hs⟩
    exact ⟨v,List.mem_cons_of_mem _ hv,hr,hp⟩

variable (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
  (hm : Minimizes minimize q (2*k*m)) (hd : Disjoint O R)
  (hv : fits B (2*k) (counts a R O))

include h hb hex hm hd hv

theorem test_spec {t : Trial m} (ht : t ∈ candidates O) :
    ((test minimize k a O R t).run oracle = true ↔ Legal B k a O R t) ∧
    (test minimize k a O R t).cost oracle ≤ 2 * ((q+1)*m) := by
  obtain ⟨he,hf⟩ := candidate_mem.mp ht
  obtain ⟨hl,hr⟩ := trial_bound hv hb hd he hf
  obtain ⟨h₁,_,c₁⟩ := feasible_spec h hb hex hm hl
  obtain ⟨h₂,_,c₂⟩ := feasible_spec h hb hex hm hr
  constructor
  · simp only [test,Plan.run_bind,Plan.run,Bool.and_eq_true,h₁,h₂,Legal,he,hf,true_and]
  · simp only [test,Plan.cost_bind,Plan.cost]
    omega

/-- One legal move is found among at most |O|² trials. If the submodular
minimizer needs at most q calls per objective of magnitude ≤ 2km, the two
feasibility tests per trial together use at most 2(q+1)m independence calls. -/
theorem find_move (ho : O.Nonempty) :
    (∃ t, (search minimize k a O R).run oracle = some t ∧ Legal B k a O R t) ∧
    (search minimize k a O R).cost oracle ≤ O.card^2 * (2 * ((q+1)*m)) := by
  have ht := fun t (hu : t ∈ candidates O) => test_spec h hb hex hm hd hv hu
  constructor
  · obtain ⟨t,hl⟩ := exists_legal hb hex ho hd hv
    have hu : t ∈ candidates O := candidate_mem.mpr ⟨hl.1,hl.2.1⟩
    obtain ⟨u,hc,hr,hp⟩ := scan_finds (oracle := oracle) (test minimize k a O R)
      (candidates O) ⟨t,hu,(ht t hu).1.mpr hl⟩
    exact ⟨u,hr,(ht u hc).1.mp hp⟩
  · rw [← candidate_count]
    exact scan_cost _ _ fun t hu => (ht t hu).2

end ThinTrees.MoveSearch
