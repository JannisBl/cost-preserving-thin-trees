module

public import ThinTrees.MoveQueries
public import PortedSDP.EllipsoidCover

@[expose] public section

/-! # Query plans for separation by a rational ellipsoid

A probe returns both a candidate set and the outward normal at the
current center. Keeping those outputs together makes the cover theorem
apply to exactly the candidates visited on the executed path.
-/

noncomputable section
namespace ThinTrees.MoveSearch.SFM
open SmoothedSDP.Ellipsoid

abbrev Probe (m : ℕ) :=
  (Fin m → ℚ) → Plan (Subsets m) ℤ (Subsets m × (Fin m → ℚ))

variable {m : ℕ}

private def compareSets (U V : Subsets m) : MinPlan m :=
  .ask U fun u => .ask V fun v => .done (if u ≤ v then U else V)

private theorem compare_bound (f : Subsets m → ℤ) (U V : Subsets m) :
    f ((compareSets U V).run f) ≤ f U ∧ f ((compareSets U V).run f) ≤ f V := by
  simp only [compareSets, Plan.run]
  split <;> constructor <;> omega

/-- The initial candidate is the empty set. Each subsequent comparison
costs exactly two calls to the value oracle. -/
private def scan (P : Probe m) (B : ℕ) :
    ℕ → Plan (Subsets m) ℤ (State (Fin m) × Subsets m)
  | 0 => .done (initial (Fin m) B, ∅)
  | t+1 => (scan P B t).bind fun current =>
      (P current.1.z).bind fun answer =>
      (compareSets current.2 answer.1).bind fun best =>
      .done (update B current.1 answer.2, best)

private def grad (P : Probe m) (f : Subsets m → ℤ) (x : Fin m → ℚ) :=
  ((P x).run f).2

private theorem scan_state (P : Probe m) (B : ℕ) (f : Subsets m → ℤ) (t : ℕ) :
    ((scan P B t).run f).1 = run B (grad P f) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [scan, Plan.run_bind, Plan.run, ih]
    rfl

private theorem scan_best (P : Probe m) (B : ℕ) (f : Subsets m → ℤ) (t : ℕ) :
    ∀ j < t, f ((scan P B t).run f).2 ≤ f ((P (run B (grad P f) j).z).run f).1 := by
  induction t with
  | zero => exact fun j hj => (Nat.not_lt_zero j hj).elim
  | succ t ih =>
    intro j hj
    simp only [scan, Plan.run_bind, Plan.run, scan_state]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact (compare_bound f _ _).1.trans (ih j hj')
    · exact (compare_bound f _ _).2

/-- Visit every center needed by the covering bound. -/
def search (P : Probe m) (B : ℕ) : MinPlan m :=
  (scan P B (steps m B + 1)).bind fun current => .done current.2

theorem search_cost (P : Probe m) (B : ℕ) (f : Subsets m → ℤ)
    (hc : ∀ x, (P x).cost f ≤ m+1) :
    (search P B).cost f ≤ (steps m B + 1) * (m+3) := by
  have h (t : ℕ) : (scan P B t).cost f ≤ t * (m+3) := by
    induction t with
    | zero => simp [scan, Plan.cost]
    | succ t ih =>
      have hp := hc ((scan P B t).run f).1.z
      simp only [scan, Plan.cost_bind, compareSets, Plan.cost, Nat.succ_mul]
      omega
  simpa only [search, Plan.cost_bind, Plan.cost, Nat.add_zero] using h (steps m B + 1)

theorem search_correct [NeZero m] (P : Probe m) (B : ℕ) (f : Subsets m → ℤ)
    (S : Subsets m) (z : Fin m → ℝ) (hz : z ⬝ᵥ z ≤ ((2:ℝ)^B)^2)
    (sep : ∀ x w, (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^B)⁻¹)^2 →
      f S < f ((P x).run f).1 → embed ((P x).run f).2 ⬝ᵥ (w - embed x) < 0) :
    f ((search P B).run f) ≤ f S := by
  obtain ⟨i,w,hw,hcut⟩ := covers B (grad P f) z hz
  have hb := scan_best P B f (steps m B + 1) i.val (by simpa using i.isLt)
  simp only [search, Plan.run_bind, Plan.run]
  refine hb.trans (le_of_not_gt fun h => ?_)
  exact hcut.not_gt (sep (run B (grad P f) i.val).z w hw h)

end ThinTrees.MoveSearch.SFM
