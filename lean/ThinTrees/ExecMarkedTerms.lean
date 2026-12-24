module

public import ThinTrees.ExecMarkedChoice

@[expose] public section

/-! # Write and evaluate the weighted list of pair expressions -/

namespace ThinTrees.Runtime.MarkedRun
open Turing.MultiTapeTM ComputableInPolyTime Centers
open Form Refined Marked.Instance

abbrev Term := ℚ × Arc
abbrev Sum := List (List Term)
abbrev encTerm := encProd encRat encArc
abbrev encSum := encList (encList encTerm)

def weightedPairs (t : ℕ) (ar : List Arc) :=
  ar.map fun a => (rationalFactor t ar.length,a)

def terms (u : Task) : Sum := (select u).map (weightedPairs u.1.1)

theorem weightedPairs_time : ComputableInPolyTime (fun p => weightedPairs p.1 p.2)
    (encProd encUnary encArcs) (encList encTerm) := by
  have hl := snd encUnary encArcs
  exact mapWith (id' (encIn := encTerm))
    (Deletion.factor_time (fst encUnary encArcs) hl.length_list') hl

theorem terms_time : ComputableInPolyTime terms encTask encSum :=
  mapWith weightedPairs_time (fst encSetup encMarks).fst' select_time

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} {I : Type} [Fintype I] [DecidableEq I]
    {M : Marked.Instance I (Fin A.q) (Vertex n)}

def termValue (f : Vertex n → Vertex n → ℝ) (p : Term) : ℝ :=
  let i := p.2.1
  let j := p.2.2
  let v := Fin.ofNat (n+1)
  p.1 * (f (v i.1.2) (v j.1.2) - f (v i.1.2) (v i.2.1) - f (v j.1.2) (v j.2.1))

def value (Z : Sum) (f : Vertex n → Vertex n → ℝ) : ℝ :=
  (Z.map (fun l => (l.map (termValue f)).sum)).sum

theorem nonnegative (u : Task) : ∀ l ∈ terms u, ∀ p ∈ l, 0 ≤ p.1 := by
  intro l hl p hp
  obtain ⟨ar,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  unfold rationalFactor
  dsimp only
  positivity

theorem coord (v : Vertex n) : Fin.ofNat (n+1) v.val = v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)

omit [Fintype I] [DecidableEq I] in
theorem termValue_eq (a : Chart M) (hk : M.κ = (kappa t:ℝ))
    (f : Vertex n → Vertex n → ℝ) (k : ℕ) (i j : I) :
    termValue f (rationalFactor t k,a.e i,a.e j) = M.coefficient k * M.term f i j := by
  simp only [termValue,a.x,a.y,coord,rationalFactor_eq,coefficient,hk]
  rfl

theorem value_eq (a : Chart M) (hk : M.κ = (kappa t:ℝ))
    (L : Selection M) (s : ∀ f, Fin (L.S f).card ≃ ↥(L.S f))
    (hs : select (task A a) = matchesOn L s a.e) (f : Vertex n → Vertex n → ℝ) :
    value (terms (task A a)) f = M.form (M.demand L.S L.g) f := by
  rw [value,terms,hs,demand_eval (M := M) L.S L.g f (fun i j hj => (L.color i j hj).1)]
  simp only [matchesOn,List.map_ofFn,List.sum_ofFn,Function.comp_def,weightedPairs,
    List.length_ofFn,show (task A a).1.1 = t from rfl,termValue_eq a hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (M.coefficient (L.S i).card * ·)
  let w := fun j => M.term f j (L.g i j)
  exact ((s i).sum_comp (fun j => w j.val)).trans (Finset.sum_coe_sort _ w)

end
end ThinTrees.Runtime.MarkedRun
