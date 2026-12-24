module

public import ThinTrees.ThresholdRows

@[expose] public section

/-! # Exact rational evaluation of explicit midpoint rows

The chart uses rational arithmetic at rational vectors, including all
fixed entries. Every scalar constraint and supporting plane is therefore
rational when evaluated on the chart. The PSD row uses the vector from
rational symmetric elimination.
-/

noncomputable section
namespace ThinTrees.Threshold
open Matrix Midpoint Midpoint.Program

def Q (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

/-- Read the rational representative of an input stored by its real embedding. -/
def repr (x : ℝ) : ℚ := Function.invFun (fun q : ℚ => (q:ℝ)) x

namespace Q
variable {x y : ℝ}

lemma repr_eq (h : Q x) : (Threshold.repr x:ℝ) = x := Function.invFun_eq h

lemma rat (q : ℚ) : Q (q:ℝ) := ⟨q,rfl⟩
lemma zero : Q 0 := ⟨0,Rat.cast_zero⟩
lemma one : Q 1 := ⟨1,Rat.cast_one⟩
lemma two : Q 2 := ⟨2,by norm_num⟩
lemma four : Q 4 := ⟨4,by norm_num⟩

lemma add (a : Q x) (b : Q y) : Q (x+y) :=
  ⟨Threshold.repr x + Threshold.repr y,by rw [Rat.cast_add,a.repr_eq,b.repr_eq]⟩

lemma sub (a : Q x) (b : Q y) : Q (x-y) :=
  ⟨Threshold.repr x - Threshold.repr y,by rw [Rat.cast_sub,a.repr_eq,b.repr_eq]⟩

lemma mul (a : Q x) (b : Q y) : Q (x*y) :=
  ⟨Threshold.repr x * Threshold.repr y,by rw [Rat.cast_mul,a.repr_eq,b.repr_eq]⟩

lemma div (a : Q x) (b : Q y) : Q (x/y) :=
  ⟨Threshold.repr x / Threshold.repr y,by rw [Rat.cast_div,a.repr_eq,b.repr_eq]⟩

lemma pow (a : Q x) (n : ℕ) : Q (x^n) :=
  ⟨Threshold.repr x ^ n,by rw [Rat.cast_pow,a.repr_eq]⟩

lemma ite {p : Prop} [Decidable p] (a : Q x) (b : Q y) : Q (if p then x else y) := by
  split <;> assumption

lemma sum {I : Type} {s : Finset I} {f : I → ℝ} (h : ∀ i, Q (f i)) : Q (∑ i ∈ s, f i) := by
  refine ⟨∑ i ∈ s, Threshold.repr (f i),?_⟩
  rw [Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).repr_eq

lemma sign (h : x = 1 ∨ x = -1) : Q x := by
  rcases h with rfl|rfl
  · exact one
  exact ⟨-1,by norm_num⟩

lemma project {V L : Type} [DecidableEq V] (idx : V → V → L)
    {d : ℝ} (hd : Q d) (x : L → ℚ) (i j : V) :
    Q (Chart.project idx d (Chart.cast x) i j) :=
  hd.ite (((rat _).add (rat _)).div two)

end Q

variable {V E G D : Type}

structure Coeffs (P : Program V E G D) : Prop where
  C : Q P.C
  eps : Q P.ε
  p : ∀ e, Q (P.p e)
  q : ∀ a, Q (P.q a)
  t : ∀ d, Q (P.t d)

lemma Coeffs.A {P : Program V E G D} (h : Coeffs P) : Q P.A :=
  Q.four.div (h.eps.pow 2)

structure Entries (X : Point V E G D) : Prop where
  N : ∀ i j, Q (X.N i j)
  s : ∀ e, Q (X.s e)
  u : ∀ a, Q (X.u a)
  c : ∀ a, Q (X.c a)
  D : ∀ a i j, Q (X.D a i j)
  r : ∀ a e, Q (X.r a e)
  K : ∀ d i j, Q (X.K d i j)
  z : ∀ d e, Q (X.z d e)

theorem Entries.decode [DecidableEq E] (P : Program (E × Bool) E G D)
    (σ : E → ℝ) (U : Finset E) (x : Chart.K E G D → ℚ) (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    Entries (Chart.decode P σ U (Chart.cast x)) where
  N := Q.project Chart.Nidx Q.zero x
  s _ := Q.rat _
  u _ := Q.rat _
  c _ := Q.rat _
  D a := Q.project (Chart.Didx a) Q.zero x
  r _ e := (Q.rat _).ite ((Q.sign (hs e)).mul (Q.rat _))
  K d := Q.project (Chart.Kidx d) Q.one x
  z d e := (Q.rat _).ite ((Q.sign (hs e)).mul
    (Q.one.sub (Q.project (Chart.Kidx d) Q.one x (P.left e) (P.right e))))

section Formulas

variable {P : Program V E G D} {X Y : Point V E G D}

lemma Entries.residual (h : Entries Y) (a : G) (i j : V) : Q ((Y.N-Y.D a) i j) :=
  (h.N i j).sub (h.D a i j)

lemma Entries.psi (h : Entries Y) (hp : Coeffs P) (a : G) : Q (P.psi Y a) :=
  ((hp.q a).mul (h.c a)).add (h.D a _ _)

lemma Entries.objective [Fintype E] (h : Entries Y) (hp : Coeffs P) :
    Q (P.objective Y.N Y.s) :=
  ((Q.sum h.s).sub (((Q.one.div Q.two).add hp.eps).mul
    (Q.sum fun e => h.N (P.left e) (P.right e)))).sub
    (hp.C.mul (Q.sum fun ij => h.N ij.1 ij.2))

lemma Entries.bessel (h : Entries Y) (hx : Entries X) (hp : Coeffs P)
    (U : Finset E) (a : G) : Q (P.besselPlane U X a Y) :=
  (((Q.two.mul hp.A).mul (h.c a)).sub
    (((Q.two.mul (hx.u a)).mul (h.u a)).sub ((hx.u a).pow 2))).sub
    ((Q.sum fun e => ((Q.two.mul (hx.r a e)).mul (h.r a e)).sub ((hx.r a e).pow 2)).div Q.two)

lemma Entries.tangent (h : Entries Y) (hx : Entries X) (hp : Coeffs P)
    (a b : G) (e : E) : Q (P.tangentPlane X a b e Y) := by
  have h₁ := (hx.r a e).sub (hx.r b e)
  have h₂ := (h.r a e).sub (h.r b e)
  exact ((((hp.q b).mul (h.c a)).add (h.D a _ _)).sub (h.psi hp b)).sub
    (((hp.q b).div (Q.two.mul hp.A)).mul (((Q.two.mul h₁).mul h₂).sub (h₁.pow 2)))

lemma Entries.quadratic [Fintype V] (h : Entries Y) (d : D) (v : V → ℚ) :
    Q (Chart.cast v ⬝ᵥ Y.K d *ᵥ Chart.cast v) :=
  Q.sum fun i => (Q.rat (v i)).mul (Q.sum fun j => (h.K d i j).mul (Q.rat (v j)))

end Formulas

theorem row_rational [Fintype E] [DecidableEq E] (P : Program (E × Bool) E G D)
    (σ : E → ℝ) (U : Finset E) (β : ℚ) (x : Chart.K E G D → ℚ) (r : Row E G D)
    (Y : Point (E × Bool) E G D) (h : Coeffs P) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (hy : Entries Y) : Q (value P σ U β x r Y) := by
  have hx := Entries.decode P σ U x hs
  have readN (e : E) : Q (P.read Y.N e) := hy.N _ _
  cases r with
  | nn i j => exact hy.N i j
  | tri i j k => exact ((hy.N i j).add (hy.N j k)).sub (hy.N i k)
  | diameter i j => exact Q.two.sub (hy.N i j)
  | lower e => exact hy.s e
  | prize e => exact (h.p e).sub (hy.s e)
  | edge e => exact (readN e).sub (hy.s e)
  | subN a i j => exact hy.D a i j
  | subT a i j k => exact ((hy.D a i j).add (hy.D a j k)).sub (hy.D a i k)
  | resN a i j => exact hy.residual a i j
  | resT a i j k =>
    exact ((hy.residual a i j).add (hy.residual a j k)).sub (hy.residual a i k)
  | uLo a => exact hy.u a
  | uHi a => exact h.A.sub (hy.u a)
  | cLo a => exact hy.c a
  | cHi a => exact h.A.sub (hy.c a)
  | qc a => exact ((readN (P.edge a)).div Q.two).sub ((h.q a).mul (hy.c a))
  | psi a => exact (readN (P.edge a)).sub (hy.psi h a)
  | own a =>
    exact ((h.q a).mul (hy.r a (P.edge a))).sub
      ((Q.two.mul (hy.s (P.edge a))).sub (readN (P.edge a)))
  | bessel a => exact hy.bessel hx h U a
  | tangent a b e => exact (hy.tangent hx h a b e).ite Q.zero
  | psd d => exact hy.quadratic d (witness x d)
  | kernel d i j => exact (((h.t d).mul (hy.N i j)).sub (Q.one.sub (hy.K d i j))).ite Q.zero
  | score d e =>
    exact ((hy.z d e).sub ((h.t d).mul
      (((Q.two.sub (h.eps.div Q.two)).mul (hy.s e)).sub (readN e)))).ite Q.zero
  | target => exact (hy.objective h).sub (Q.rat β)

theorem value_rat {m : ℕ} {O : Marginal.Label m} {G D : Type}
    (P : Program (↥O × Bool) ↥O G D) (σ : ↥O → ℝ) (U : Finset ↥O)
    (β : ℚ) (x : Chart.K ↥O G D → ℚ) (r : Row ↥O G D) (y : Chart.K ↥O G D → ℚ)
    (h : PrizeAlgorithm.RationalData P) (hs : ∀ i, σ i = 1 ∨ σ i = -1) :
    Q (value P σ U β x r (Chart.decode P σ U (Chart.cast y))) := by
  obtain ⟨hc,hε,hp,hq,ht⟩ := h
  exact row_rational P σ U β x r _ ⟨hc,hε,hp,hq,ht⟩ hs (Entries.decode P σ U y hs)

end ThinTrees.Threshold
