module

public import ThinTrees.ThresholdRational

@[expose] public section

/-! # Rational arithmetic for the explicit row scan

Only the original input coefficients and signs are read through their
rational representatives. Both decoding and every subsequent row
evaluation use rational arithmetic, including all comparisons.
-/

noncomputable section
namespace ThinTrees.Threshold
open Matrix Midpoint Midpoint.Program

structure RationalPoint (E G B : Type) where
  N : Matrix (E × Bool) (E × Bool) ℚ
  s : E → ℚ
  u : G → ℚ
  c : G → ℚ
  D : G → Matrix (E × Bool) (E × Bool) ℚ
  r : G → E → ℚ
  K : B → Matrix (E × Bool) (E × Bool) ℚ
  z : B → E → ℚ

variable {E G D : Type}

def RationalPoint.real (X : RationalPoint E G D) : Point (E × Bool) E G D where
  N := X.N.map (fun q => (q:ℝ))
  s e := X.s e
  u a := X.u a
  c a := X.c a
  D a := (X.D a).map (fun q => (q:ℝ))
  r a e := X.r a e
  K d := (X.K d).map (fun q => (q:ℝ))
  z d e := X.z d e

variable [DecidableEq E] (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

def ratPoint (w : Chart.K E G D → ℚ) : RationalPoint E G D where
  N := Chart.project Chart.Nidx 0 w
  s e := w (.inr (.inl e))
  u a := w (.inr (.inr (.inl (a,.inl false))))
  c a := w (.inr (.inr (.inl (a,.inl true))))
  D a := Chart.project (Chart.Didx a) 0 w
  r a e := if e ∈ U then w (.inr (.inr (.inl (a,.inr (.inr e)))))
    else repr (σ e) * w (.inr (.inr (.inl (a,.inl false))))
  K d := Chart.project (Chart.Kidx d) 1 w
  z d e := if e ∈ U then w (.inr (.inr (.inr (d,.inr e))))
    else repr (σ e) * (1 - Chart.project (Chart.Kidx d) 1 w (P.left e) (P.right e))

theorem ratPoint_real (x : Chart.K E G D → ℚ) (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    (ratPoint P σ U x).real = Chart.decode P σ U (Chart.cast x) := by
  have he (i : E) := (Q.sign (hs i)).repr_eq
  unfold RationalPoint.real Chart.decode
  dsimp only [ratPoint]
  congr 1
  · ext i j
    simp [Chart.project,Chart.cast,apply_ite (fun q : ℚ => (q:ℝ))]
  · funext a
    ext i j
    simp [Chart.project,Chart.cast,apply_ite (fun q : ℚ => (q:ℝ))]
  · funext a e
    simp [Chart.cast,he,apply_ite (fun q : ℚ => (q:ℝ))]
  · funext d
    ext i j
    simp [Chart.project,Chart.cast,apply_ite (fun q : ℚ => (q:ℝ))]
  funext d e
  simp [Program.read,Chart.project,Chart.cast,he,apply_ite (fun q : ℚ => (q:ℝ))]

variable [Fintype E]

def ratValue (β : ℚ) (x : Chart.K E G D → ℚ) (r : Row E G D)
    (y : Chart.K E G D → ℚ) : ℚ :=
  let X := ratPoint P σ U x
  let Y := ratPoint P σ U y
  let ε := repr P.ε
  let A := 4 / ε^2
  let p := fun e => repr (P.p e)
  let q := fun a => repr (P.q a)
  let t := fun d => repr (P.t d)
  let read := fun (M : Matrix (E × Bool) (E × Bool) ℚ) (e : E) => M (P.left e) (P.right e)
  let psi := fun a => q a * Y.c a + read (Y.D a) (P.edge a)
  match r with
  | .nn i j => Y.N i j
  | .tri i j k => Y.N i j + Y.N j k - Y.N i k
  | .diameter i j => 2 - Y.N i j
  | .lower e => Y.s e
  | .prize e => p e - Y.s e
  | .edge e => read Y.N e - Y.s e
  | .subN a i j => Y.D a i j
  | .subT a i j k => Y.D a i j + Y.D a j k - Y.D a i k
  | .resN a i j => (Y.N - Y.D a) i j
  | .resT a i j k => (Y.N - Y.D a) i j + (Y.N - Y.D a) j k - (Y.N - Y.D a) i k
  | .uLo a => Y.u a
  | .uHi a => A - Y.u a
  | .cLo a => Y.c a
  | .cHi a => A - Y.c a
  | .qc a => read Y.N (P.edge a)/2 - q a * Y.c a
  | .psi a => read Y.N (P.edge a) - psi a
  | .own a => q a * Y.r a (P.edge a) - (2 * Y.s (P.edge a) - read Y.N (P.edge a))
  | .bessel a =>
    2*A*Y.c a - (2*X.u a*Y.u a - X.u a^2) -
      (∑ e ∈ U, (2*X.r a e*Y.r a e - X.r a e^2))/2
  | .tangent a b e => if P.edge a ≠ P.edge b then
      q b * Y.c a + read (Y.D a) (P.edge b) - psi b -
      q b / (2*A) * (2*(X.r a e - X.r b e)*(Y.r a e - Y.r b e) - (X.r a e - X.r b e)^2)
    else 0
  | .psd d => witness x d ⬝ᵥ Y.K d *ᵥ witness x d
  | .kernel d i j => if i ≠ j then t d * Y.N i j - (1 - Y.K d i j) else 0
  | .score d e => if t d * p e ≤ ε then
      Y.z d e - t d * ((2-ε/2)*Y.s e - read Y.N e) else 0
  | .target =>
    ∑ e, Y.s e - (1/2 + ε) * (∑ e, read Y.N e) -
      repr P.C * (∑ ij ∈ P.path, Y.N ij.1 ij.2) - β

set_option maxHeartbeats 800000 in
theorem ratValue_cast (β : ℚ) (x : Chart.K E G D → ℚ) (r : Row E G D)
    (y : Chart.K E G D → ℚ) (h : Coeffs P) (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    (ratValue P σ U β x r y:ℝ) = value P σ U β x r (Chart.decode P σ U (Chart.cast y)) := by
  have hp (e) := (h.p e).repr_eq
  have hq (a) := (h.q a).repr_eq
  have ht (d) := (h.t d).repr_eq
  have htest (d : D) (e : E) :
      repr (P.t d) * repr (P.p e) ≤ repr P.ε ↔ P.t d * P.p e ≤ P.ε := by
    rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,ht,hp,h.eps.repr_eq]
  unfold ratValue value
  rw [← ratPoint_real P σ U x hs,← ratPoint_real P σ U y hs]
  cases r <;>
    simp [Program.objective,Program.read,Program.psi,Program.A,besselPlane,tangentPlane,
      RationalPoint.real,Matrix.map_apply,Matrix.sub_apply,mulVec,dotProduct,Chart.cast,
      apply_ite (fun q : ℚ => (q:ℝ)),h.C.repr_eq,h.eps.repr_eq,hp,hq,ht,htest]

end ThinTrees.Threshold
