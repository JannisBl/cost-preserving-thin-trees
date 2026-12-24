module

public import ThinTrees.Lovasz
public import ThinTrees.SFMGeometry
public import ThinTrees.SFMRun
public import ThinTrees.TimePoly

@[expose] public section

/-! A value-oracle algorithm for integer submodular minimization.
Separate points outside the cube by a coordinate. In the cube, use
the Lovász extension with the best queried prefix as a candidate.
The ellipsoid cover then forces an optimal candidate to have appeared. -/

noncomputable section
namespace ThinTrees.MoveSearch.SFM
open Finset Matrix SmoothedSDP.Ellipsoid

variable {m b : ℕ}

def bad (x : Fin m → ℚ) := univ.filter fun i => x i < 0 ∨ 1 < x i

def axis (x : Fin m → ℚ) (i : Fin m) : Fin m → ℚ :=
  fun j => if j = i then (if x i < 0 then -1 else 1) else 0

theorem axis_strict {x : Fin m → ℚ} {i : Fin m} (hi : i ∈ bad x)
    {w : Fin m → ℝ} (hw : 0 ≤ w i ∧ w i ≤ 1) :
    embed (axis x i) ⬝ᵥ (w - embed x) < 0 := by
  have hh := (mem_filter.mp hi).2
  simp only [embed,dotProduct,Pi.sub_apply,axis,apply_ite (fun z : ℚ => (z:ℝ)),
    Rat.cast_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  by_cases hn : x i < 0
  · have hr : (x i:ℝ) < 0 := by exact_mod_cast hn
    simp [hn]
    linarith
  · have hr : 1 < (x i:ℝ) := by exact_mod_cast hh.resolve_left hn
    simp [hn]
    linarith

def probe : Probe m := fun x =>
  if h : (bad x).Nonempty then .done (∅,axis x ((bad x).min' h))
  else (Lovasz.separate x).bind fun a => .done (a.T,fun i => (a.d i:ℚ))

theorem probe_cost (x : Fin m → ℚ) (f : Subsets m → ℤ) : (probe x).cost f ≤ m+1 := by
  unfold probe
  split
  · exact Nat.zero_le _
  · simp only [Plan.cost_bind,Lovasz.cost,Plan.cost,add_zero,le_refl]

theorem separation {f : Subsets m → ℤ} (hs : Submodular f) (hc : ∀ S, |f S| ≤ ((2^b:ℕ):ℤ))
    (S : Subsets m) (x : Fin m → ℚ) (w : Fin m → ℝ) (hw : Near b S w)
    (hn : f S < f ((probe x).run f).1) :
    embed ((probe x).run f).2 ⬝ᵥ (w - embed x) < 0 := by
  unfold probe at *
  by_cases h : (bad x).Nonempty
  · rw [dite_eq_left h]
    exact axis_strict (min'_mem _ h) (hw.entry _).1
  · rw [dite_eq_right h] at hn ⊢
    have hx (i : Fin m) : 0 ≤ x i ∧ x i ≤ 1 := by
      have hi : ¬ (x i < 0 ∨ 1 < x i) := fun hit => h ⟨i,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
      exact ⟨le_of_not_gt fun e => hi (.inl e),le_of_not_gt fun e => hi (.inr e)⟩
    simp only [Plan.run_bind,Plan.run] at hn ⊢
    obtain ⟨_,hd,hl⟩ := Lovasz.spec hs hc hx
    refine hw.greedy x _ hd (le_trans ?_ (hl S))
    exact_mod_cast (show (1:ℤ) ≤ f ((Lovasz.separate x).run f).T - f S by omega)

def queries (s : ℕ) := (steps s (s+4) + 1) * (s+3)

theorem queries_poly : Time.Poly queries := by
  unfold queries steps periods height
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

def minimize (m b : ℕ) : MinPlan m := search probe (scale m b)

theorem minimizes (m b : ℕ) : Minimizes (minimize m b) (queries (m+b+1)) (2^b) := by
  constructor
  · intro f hs hc S
    by_cases hm : m = 0
    · subst m
      exact le_of_eq (congrArg f (Subsingleton.elim _ _))
    let : NeZero m := ⟨hm⟩
    exact search_correct probe (scale m b) f S (shifted b S) (initial S b) (separation hs hc S)
  · intro f _ _
    refine (search_cost probe (scale m b) f (fun x => probe_cost x f)).trans ?_
    let n := m+b+1
    have hm : m ≤ n := by unfold n; omega
    have hb : scale m b ≤ n+4 := by unfold scale n; omega
    change _ ≤ queries n
    unfold queries steps periods height
    gcongr

end ThinTrees.MoveSearch.SFM
