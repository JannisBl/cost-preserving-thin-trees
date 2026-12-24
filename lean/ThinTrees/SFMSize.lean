module

public import ThinTrees.IntegerSFM
public import PortedSDP.EllipsoidSize

@[expose] public section

/-! # Size of integer minimization states and separating directions

Apply the binary-size theorem for rounded ellipsoid updates to the
actual normal returned by each probe. The direction is either a signed
coordinate vector or the integer increments along a prefix chain.
-/

noncomputable section
namespace ThinTrees.MoveSearch.SFM
open SmoothedSDP SmoothedSDP.Ellipsoid

variable {m b : ℕ} {f : Subsets m → ℤ}

def normal (f : Subsets m → ℤ) (x : Fin m → ℚ) := ((probe x).run f).2

def visit (f : Subsets m → ℤ) (b t : ℕ) := run (scale m b) (normal f) t

/-- A common bound for the center, shape and probe normal, as a function
of `m+b+1`. -/
def sizeBound (s : ℕ) := stateBits s (s+4) + (5+2*(s+2))

theorem sizeBound_poly : Time.Poly sizeBound := by
  unfold sizeBound stateBits precision steps periods height
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add |
    apply Time.Poly.mul

private theorem int_width {d : ℤ} (hd : |d| ≤ 2 * ((2^b : ℕ):ℤ)) :
    ratBinarySize (d:ℚ) ≤ 5+2*(b+2) := by
  have h : d.natAbs ≤ 2^(b+1) := by
    rw [pow_succ,mul_comm]
    rw [← Int.natCast_natAbs] at hd
    exact_mod_cast hd
  have hh : d.natAbs.size ≤ b+2 := by
    apply Nat.size_le.mpr
    exact h.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))
  simp only [ratBinarySize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
  omega

theorem normal_width (hc : ∀ S, |f S| ≤ ((2^b:ℕ):ℤ)) (x : Fin m → ℚ) (i : Fin m) :
    ratBinarySize (normal f x i) ≤ 5+2*(b+2) := by
  unfold normal probe
  split
  · simp only [Plan.run,axis]
    split
    · split <;> exact le_trans (b := 7) (by decide) (by omega)
    exact le_trans (b := 7) (by decide) (by omega)
  simp only [Plan.run_bind,Plan.run]
  exact int_width (Lovasz.bound hc ∅ _ (Lovasz.nodup x) i)

/-- The scan visits the centers at times 0 through `steps m (scale m b)`,
including the last center in the covering theorem. -/
theorem visit_width (hc : ∀ S, |f S| ≤ ((2^b:ℕ):ℤ)) {t : ℕ}
    (ht : t ≤ steps m (scale m b)) :
    let u := visit f b t
    (∀ i, ratBinarySize (u.z i) ≤ sizeBound (m+b+1)) ∧
    (∀ i j, ratBinarySize (u.A i j) ≤ sizeBound (m+b+1)) ∧
    (∀ i, ratBinarySize (normal f u.z i) ≤ sizeBound (m+b+1)) := by
  intro u
  by_cases hm : m = 0
  · subst m
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let : NeZero m := ⟨hm⟩
  have ht' : t ≤ steps (Fintype.card (Fin m)) (scale m b) := by simpa using ht
  obtain ⟨hz,ha⟩ := state_size ht' (run_bounds (normal f) ht')
  have hs : stateBits (Fintype.card (Fin m)) (scale m b) ≤ sizeBound (m+b+1) := by
    unfold sizeBound
    apply le_trans _ (Nat.le_add_right _ _)
    rw [Fintype.card_fin]
    have hd : m ≤ m+b+1 := by omega
    have hb : scale m b ≤ m+b+1+4 := by unfold scale; omega
    unfold stateBits precision steps periods height
    gcongr
  refine ⟨fun i => (hz i).trans hs,fun i j => (ha i j).trans hs,
    fun i => (normal_width hc u.z i).trans ?_⟩
  unfold sizeBound
  omega

end ThinTrees.MoveSearch.SFM
