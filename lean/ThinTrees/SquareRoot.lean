module

public import Mathlib

@[expose] public section

/-! # Binary precision for a signed square root

The absolute values of the frame coordinates are at most two. On this
interval one rational comparison per bit gives the requested accuracy.
-/

namespace ThinTrees.Frame

def bracket (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,2)
  | n+1 =>
    let p := bracket q n
    let c := (p.1+p.2)/2
    if c^2 ≤ q then (c,p.2) else (p.1,c)

theorem bracket_spec {q : ℚ} {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2) (he : x^2 = (q:ℝ)) (n : ℕ) :
    let p := bracket q n
    0 ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ x ∧ x ≤ p.2 ∧ (p.2:ℝ)-p.1 = 2*(1/2:ℝ)^n := by
  induction n with
  | zero => simpa [bracket] using And.intro hx hu
  | succ n ih =>
    let p := bracket q n
    let c := (p.1+p.2)/2
    have hc : (c:ℝ) = ((p.1:ℝ)+p.2)/2 := by simp [c]
    have ha : 0 ≤ (p.1:ℝ) := ih.1
    have hl : (p.1:ℝ) ≤ x := ih.2.1
    have hh : x ≤ p.2 := ih.2.2.1
    have hw : (p.2:ℝ)-p.1 = 2*(1/2:ℝ)^n := ih.2.2.2
    have h0 : (0:ℝ) ≤ c := by linarith
    rw [bracket]
    change let a := if c^2 ≤ q then (c,p.2) else (p.1,c)
           0 ≤ (a.1:ℝ) ∧ (a.1:ℝ) ≤ x ∧ x ≤ a.2 ∧ (a.2:ℝ)-a.1 = 2*(1/2:ℝ)^(n+1)
    split
    · rename_i h
      have h' : (c:ℝ)^2 ≤ q := by exact_mod_cast h
      exact ⟨h0,by change (c:ℝ) ≤ x; nlinarith,hh,by dsimp only; rw [pow_succ]; linarith⟩
    · rename_i h
      have h' : (q:ℝ) < (c:ℝ)^2 := by exact_mod_cast lt_of_not_ge h
      exact ⟨ha,hl,by change x ≤ (c:ℝ); nlinarith,by dsimp only; rw [pow_succ]; linarith⟩

def coordinate (a r : ℚ) (bits : ℕ) : ℚ :=
  let y := (bracket (a^2*r) (bits+1)).1
  if a < 0 then -y else y

theorem coordinate_error {a r : ℚ} (hr : 0 ≤ (r:ℝ))
    (hu : ((a:ℝ)*Real.sqrt r)^2 ≤ 4) (bits : ℕ) :
    |(coordinate a r bits : ℝ) - (a:ℝ)*Real.sqrt r| ≤ (1/2:ℝ)^bits := by
  let x := (a:ℝ)*Real.sqrt r
  have he : |x|^2 = ((a^2*r:ℚ):ℝ) := by
    rw [sq_abs,show x = (a:ℝ)*Real.sqrt r from rfl,mul_pow,Real.sq_sqrt hr]
    push_cast
    rfl
  have hh : |x| ≤ 2 := by
    have hh' : |x|^2 ≤ 4 := by rw [sq_abs]; exact hu
    nlinarith
  obtain ⟨_,hl,hb,hw⟩ := bracket_spec (abs_nonneg _) hh he (bits+1)
  rw [pow_succ (1/2 : ℝ) bits] at hw
  unfold coordinate
  by_cases ha : a < 0
  · rw [abs_of_nonpos (show x ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast ha.le) (Real.sqrt_nonneg _))] at hl hb
    simp only [ha,ite_true,Rat.cast_neg,abs_le]
    unfold x at hl hb
    constructor <;> linarith
  · rw [abs_of_nonneg (show 0 ≤ x from mul_nonneg
      (by exact_mod_cast le_of_not_gt ha) (Real.sqrt_nonneg _))] at hl hb
    simp only [ha,ite_false,abs_le]
    unfold x at hl hb
    constructor <;> linarith

end ThinTrees.Frame
