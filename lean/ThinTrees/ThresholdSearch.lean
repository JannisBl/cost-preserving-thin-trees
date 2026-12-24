module

public import ThinTrees.OptTimeArithmetic
public import ThinTrees.TimePoly
public import PortedSDP.EllipsoidCover
public import PortedSDP.EllipsoidSize

@[expose] public section

/-! A rational central-cut test for weak feasibility. The local procedure
returns none for acceptance, and an outward gradient on rejection.
The history uses only these returned gradients. No feasible point or
lower bound on the optimal value is needed to construct a query. -/

noncomputable section
namespace ThinTrees.Threshold
open SmoothedSDP SmoothedSDP.Ellipsoid Matrix Optimization

variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Oracle (K : Type) := (K → ℚ) → Option (K → ℚ)

def gradient (o : Oracle K) (x : K → ℚ) := (o x).getD 0

def test (o : Oracle K) (B : ℕ) : Bool :=
  decide (∃ i, o (queries B (gradient o) i) = none)

theorem accepted {o : Oracle K} {B : ℕ} (h : test o B = true) :
    ∃ x, o x = none := by
  obtain ⟨i,hi⟩ := of_decide_eq_true h
  exact ⟨_,hi⟩

theorem rejected {o : Oracle K} {B : ℕ} (h : test o B = false)
    (z : K → ℝ) (hz : z ⬝ᵥ z ≤ ((2:ℝ)^B)^2)
    (hcut : ∀ x g, o x = some g → ∀ w : K → ℝ,
      (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^B)⁻¹)^2 → embed g ⬝ᵥ (w - embed x) < 0) : False := by
  have step (i) := show o (queries B (gradient o) i) ≠ none from
    fun hi => of_decide_eq_false h ⟨i, hi⟩
  cases isEmpty_or_nonempty K with
  | inl hK =>
    let i : Fin (steps (Fintype.card K) B + 1) := 0
    obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp (step i)
    have hu := hcut _ _ hg z (by simp)
    simp [dotProduct] at hu
  | inr hK =>
    obtain ⟨i,w,hw,hu⟩ := covers B (gradient o) z hz
    obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp (step i)
    have he : gradient o (queries B (gradient o) i) = g := by simp [gradient,hg]
    rw [he] at hu
    exact hu.not_gt (hcut _ _ hg w hw)

theorem state_width (o : Oracle K) (B : ℕ) (i : Fin (steps (Fintype.card K) B + 1)) :
    let v := run B (gradient o) i.val
    (∀ j, ratBinarySize (v.z j) ≤ stateBits (Fintype.card K) B) ∧
      ∀ j k, ratBinarySize (v.A j k) ≤ stateBits (Fintype.card K) B := by
  cases isEmpty_or_nonempty K with
  | inl hK => exact ⟨fun j => isEmptyElim j,fun j => isEmptyElim j⟩
  | inr hK =>
    have ht := Nat.le_of_lt_succ i.isLt
    exact state_size ht (run_bounds (gradient o) ht)

def width (q : ℚ) := max q.num.natAbs.size q.den.size
theorem width_bits (q : ℚ) : Bits (width q) q :=
  ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))⟩

def precision (ε r : ℚ) (d : ℕ) := 10+(4+(width ε + width ε))+(1+d+1)+width r

theorem precision_outer (ε r : ℚ) (d : ℕ) :
    10 * (4 / (ε:ℝ)^2) * (1 + d) ≤ (2:ℝ)^precision ε r d := by
  have ho := ((Bits.natural 10).mul ((Bits.natural 4).div
    ((width_bits ε).mul (width_bits ε)))).mul ((Bits.natural 1).add (Bits.natural d))
  have hb := (le_abs_self _).trans (ho.mono (Nat.le_add_right _ (width r))).abs_le
  rw [pow_two,precision]
  exact_mod_cast hb

theorem precision_inner (ε r : ℚ) (d : ℕ) (hr : 0 < r) :
    ((2:ℝ)^precision ε r d)⁻¹ ≤ (r:ℝ) := by
  have hi : (r:ℝ)⁻¹ ≤ (2:ℝ)^precision ε r d := by
    have hb := ((width_bits r).inv.mono (show width r ≤ precision ε r d from Nat.le_add_left ..)).abs_le
    exact_mod_cast (le_abs_self _).trans hb
  simpa using one_div_le_one_div_of_le (by positivity : 0 < (r:ℝ)⁻¹) hi

def bound (s : ℕ) := 10+(4+(s+s))+(1+s+1)+s

theorem bound_poly : Time.Poly bound := by
  unfold bound
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add

theorem calls_poly : Time.Poly (fun s => steps s (bound s) + 1) := by
  unfold steps periods height
  repeat' first | exact bound_poly | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.mul | apply Time.Poly.add

theorem state_poly : Time.Poly (fun s => stateBits s (bound s)) := by
  unfold stateBits SmoothedSDP.Ellipsoid.precision steps periods height
  repeat' first | exact bound_poly | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.mul | apply Time.Poly.add

end ThinTrees.Threshold
