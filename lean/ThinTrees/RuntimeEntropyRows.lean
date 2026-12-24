module

public import ThinTrees.RuntimeEntropyPoly

@[expose] public section

/-! # Compilation of the explicit threshold inequalities

All rows except the PSD rows are sparse polynomials in the center,
the vector under test and the current objective threshold. Compile the
rational formulas once, keeping all three arguments free. -/

noncomputable section
namespace ThinTrees.RuntimeThreshold
open Midpoint Midpoint.Program Threshold
open RuntimeEllipsoid (vector)
open scoped Classical

variable {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    (e : Fin (Fintype.card (Chart.K E G D)) ≃ Chart.K E G D)
    (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

local infixl:65 " -ₚ " => minus
local infixl:70 " *ₚ " => times

def wire (c : Bool) (k : Chart.K E G D) := variableAt (false,c,(e.symm k).val)

def proj (idx : (E × Bool) → (E × Bool) → Chart.K E G D) (d : ℚ)
    (i j : E × Bool) : Expr :=
  if i = j then lit d else (wire e false (idx i j) ++ wire e false (idx j i)) *ₚ lit (2⁻¹)

def radial (c : Bool) (a : G) (i : E) :=
  if i ∈ U then wire e c (.inr (.inr (.inl (a,.inr (.inr i)))))
  else lit (Threshold.repr (σ i)) *ₚ wire e c (.inr (.inr (.inl (a,.inl false))))

def field (d : D) (i : E) :=
  if i ∈ U then wire e false (.inr (.inr (.inr (d,.inr i))))
  else lit (Threshold.repr (σ i)) *ₚ
    (lit 1 -ₚ proj e (Chart.Kidx d) 1 (P.left i) (P.right i))

def compile (r : Row E G D) : Expr :=
  let ε := Threshold.repr P.ε
  let A := 4 / ε^2
  let N := proj e Chart.Nidx 0
  let M := fun a => proj e (Chart.Didx a) 0
  let Z := fun a i j => N i j -ₚ M a i j
  let s := fun i => wire e false (.inr (.inl i))
  let u := fun c a => wire e c (.inr (.inr (.inl (a,.inl false))))
  let v := fun a => wire e false (.inr (.inr (.inl (a,.inl true))))
  let w := radial e σ U
  let q := fun a => Threshold.repr (P.q a)
  let t := fun d => Threshold.repr (P.t d)
  let read := fun (L : (E × Bool) → (E × Bool) → Expr) i => L (P.left i) (P.right i)
  let psi := fun a => lit (q a) *ₚ v a ++ read (M a) (P.edge a)
  let sq := fun a b => (lit 2 *ₚ a *ₚ b -ₚ a *ₚ a)
  match r with
  | .nn i j => N i j
  | .tri i j k => (N i j ++ N j k) -ₚ N i k
  | .diameter i j => lit 2 -ₚ N i j
  | .lower i => s i
  | .prize i => lit (Threshold.repr (P.p i)) -ₚ s i
  | .edge i => read N i -ₚ s i
  | .subN a i j => M a i j
  | .subT a i j k => (M a i j ++ M a j k) -ₚ M a i k
  | .resN a i j => Z a i j
  | .resT a i j k => (Z a i j ++ Z a j k) -ₚ Z a i k
  | .uLo a => u false a
  | .uHi a => lit A -ₚ u false a
  | .cLo a => v a
  | .cHi a => lit A -ₚ v a
  | .qc a => read N (P.edge a) *ₚ lit (2⁻¹) -ₚ lit (q a) *ₚ v a
  | .psi a => read N (P.edge a) -ₚ psi a
  | .own a => lit (q a) *ₚ w false a (P.edge a) -ₚ
      (lit 2 *ₚ s (P.edge a) -ₚ read N (P.edge a))
  | .bessel a => lit (2*A) *ₚ v a -ₚ sq (u true a) (u false a) -ₚ
      total U (fun i => sq (w true a i) (w false a i)) *ₚ lit (2⁻¹)
  | .tangent a b i => if P.edge a ≠ P.edge b then
      (lit (q b) *ₚ v a ++ read (M a) (P.edge b)) -ₚ psi b -ₚ lit (q b / (2*A)) *ₚ
        sq (w true a i -ₚ w true b i) (w false a i -ₚ w false b i)
    else lit 0
  | .psd _ => lit 0
  | .kernel d i j => if i ≠ j then lit (t d) *ₚ N i j -ₚ
      (lit 1 -ₚ proj e (Chart.Kidx d) 1 i j) else lit 0
  | .score d i => if t d * Threshold.repr (P.p i) ≤ ε then
      field e P σ U d i -ₚ lit (t d) *ₚ (lit (2-ε/2) *ₚ s i -ₚ read N i)
    else lit 0
  | .target => total Finset.univ s -ₚ lit (1/2 + ε) *ₚ total Finset.univ (read N) -ₚ
      lit (Threshold.repr P.C) *ₚ total P.path (fun ij => N ij.1 ij.2) -ₚ variableAt (true,false,0)

variable (b : ℚ) (x y : Chart.K E G D → ℚ)

omit [DecidableEq E] in
theorem val_wire (c : Bool) (k : Chart.K E G D) :
    val b (vector e x) (vector e y) (wire e c k) = if c then x k else y k := by
  simp only [wire,val_variableAt,arg,vector,Runtime.lookup,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false]

theorem val_proj (idx : (E × Bool) → (E × Bool) → Chart.K E G D) (d : ℚ)
    (i j : E × Bool) :
    val b (vector e x) (vector e y) (proj e idx d i j) = Chart.project idx d y i j := by
  simp [proj,apply_ite (val _ _ _),val_wire,Chart.project,div_eq_mul_inv]

set_option maxHeartbeats 1600000 in
theorem compile_eq (r : Row E G D) (hr : ∀ d, r ≠ .psd d) :
    val b (vector e x) (vector e y) (compile e P σ U r) = ratValue P σ U b x r y := by
  cases r <;> try exact (hr _ rfl).elim
  all_goals
    simp only [compile,ratValue,ratPoint,field,radial,Matrix.sub_apply,
      apply_ite (val b (vector e x) (vector e y)),val_minus,val_append,val_lit,val_total,
      val_times,val_proj,val_wire,ite_true,Bool.false_eq_true,ite_false,val_variableAt,arg,
      div_eq_mul_inv,pow_two]

end ThinTrees.RuntimeThreshold
