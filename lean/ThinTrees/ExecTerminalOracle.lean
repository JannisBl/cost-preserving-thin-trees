module

public import ThinTrees.RuntimePresentation

@[expose] public section

/-! # Grounded SDP separation with an explicit order

The proof of TerminalOracle.oracle_spec works with any complete lists
of scalar inequalities and pivot positions. Use exactly the supplied
lists on every call to keep the oracle uniform across dimensions.
-/

noncomputable section
namespace ThinTrees.ExecTerminal
open Matrix SmoothedSDP.Ellipsoid Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open RuntimeTerminal (Scalar scalar)
open Optimization.Symmetric (eliminate)
open scoped Classical

variable {V E G B : Type} [DecidableEq V]
variable (P : Program V E G B) (σ : E → ℝ) (g : V)

private def row (i : Scalar V E) (w : K V E → ℝ) : ℝ :=
  match i with
  | .inl e => (decode σ w).d e
  | .inr (.inl e) => selected σ e - (decode σ w).d e
  | .inr (.inr t) => (decode σ w).α t

private theorem row_cast (i : Scalar V E) (x : K V E → ℚ) :
    (scalar σ i x:ℝ) = row σ i (embed x) := by
  rcases i with e | e | t <;>
    simp [RuntimeTerminal.scalar,row,← answer_real,RationalVariables.real,selected,apply_ite (fun a : ℚ => (a:ℝ))]

private theorem row_affine (i : Scalar V E) (w z : K V E → ℝ) (a b : ℝ) (h : a+b=1) :
    row σ i (a • w + b • z) = a*row σ i w + b*row σ i z := by
  rcases i with e | e | t
  · by_cases he : σ e = 1 <;> simp [row,decode,he]
  · by_cases he : σ e = 1 <;> simp [row,decode,selected,he]
    linear_combination -h
  · by_cases ht : Distinct t <;> simp [row,decode,ht]


variable [Fintype V] [Fintype E]
private def witness (v : V → ℚ) (w : K V E → ℝ) :=
  test (zeroAt g (embed v)) (slack P σ (decode σ w))

def witnessQ (v : V → ℚ) (x : K V E → ℚ) :=
  v ⬝ᵥ matrixQ P σ g x *ᵥ v

private theorem witness_cast (c ε : ℚ) (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε)
    (v : V → ℚ) (x : K V E → ℚ) :
    (witnessQ P σ g v x:ℝ) = witness P σ g v (embed x) := by
  rw [witnessQ,Optimization.Symmetric.value_cast,matrix_cast P σ g c ε hc he,ground_test]
  rfl

private theorem witness_affine (v : V → ℚ) (w z : K V E → ℝ) (a b : ℝ) (h : a+b=1) :
    witness P σ g v (a • w + b • z) =
      a*witness P σ g v w + b*witness P σ g v z := by
  have ht (t : SDP.Triple V) : (decode σ (a • w + b • z)).α t =
      a*(decode σ w).α t + b*(decode σ z).α t :=
    row_affine σ (.inr (.inr t)) w z a b h
  have hu (e : E) : selected σ e - (decode σ (a • w + b • z)).d e =
      a*(selected σ e - (decode σ w).d e) + b*(selected σ e - (decode σ z).d e) :=
    row_affine σ (.inr (.inl e)) w z a b h
  simp only [witness,slack,primalSlack,map_sub,map_add,map_smul,map_sum,smul_eq_mul,
    hu,ht,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show b = 1-a by linarith]
  ring

private theorem direction {A : Type} [Fintype A] [DecidableEq A]
    (F : (A → ℝ) → ℝ) (H : (A → ℚ) → ℚ)
    (hf : ∀ w z a b, a+b=1 → F (a • w + b • z) = a*F w + b*F z)
    (hH : ∀ x, (H x:ℝ) = F (embed x)) (x : A → ℚ) (w : A → ℝ) (hlt : F (embed x) < F w) :
    embed (Program.Chart.outward H) ⬝ᵥ (w - embed x) < 0 := by
  have he : embed (Program.Chart.outward H) = fun i => F 0 - F (Pi.single i 1) := by
    funext i
    have h₀ : embed (0 : A → ℚ) = 0 := Program.Chart.cast_zero
    have hi : embed (Pi.single i 1) = Pi.single i 1 := Program.Chart.cast_single i
    change ((H 0 - H (Pi.single i 1):ℚ):ℝ) = _
    rw [Rat.cast_sub,hH,hH,h₀,hi]
  rw [he,dotProduct_sub,Program.Chart.affine_dot F hf,Program.Chart.affine_dot F hf]
  linarith


variable (r : List (Scalar V E)) (u : List V)
def bad (x : K V E → ℚ) :=
  r.find? fun i => decide (scalar σ i x < 0)

def oracle : Threshold.Oracle (K V E) := fun x =>
  match bad σ r x with
  | some i => some (Program.Chart.outward (scalar σ i))
  | none => (eliminate u (matrixQ P σ g x)).map fun v =>
      Program.Chart.outward (witnessQ P σ g v)

theorem oracle_spec (hr : ∀ i, i ∈ r) (hu : ∀ i, i ∈ u)
    (c ε : ℚ) (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε) (x : K V E → ℚ) :
    match oracle P σ g r u x with
    | none => Primal P σ (decode σ (embed x))
    | some v => ∀ w : K V E → ℝ, Primal P σ (decode σ w) → embed v ⬝ᵥ (w - embed x) < 0 := by
  unfold oracle
  cases hi : bad σ r x with
  | some i =>
    have hq : scalar σ i x < 0 := by simpa using List.find?_some hi
    have hn : row σ i (embed x) < 0 := by rw [← row_cast]; exact_mod_cast hq
    intro w hw
    have hh : 0 ≤ row σ i w := by
      rcases i with e | e | t
      · exact hw.lo e
      · exact sub_nonneg.mpr (hw.hi e)
      exact hw.alpha t
    exact direction _ _ (row_affine σ i) (row_cast σ i) x w (hn.trans_le hh)
  | none =>
    have hrow (i : Scalar V E) : 0 ≤ row σ i (embed x) := by
      have hq : 0 ≤ scalar σ i x := by
        unfold bad at hi
        simpa using List.find?_eq_none.mp hi i (hr i)
      rw [← row_cast]
      exact_mod_cast hq
    have hm := matrix_cast P σ g c ε hc he x
    have hs : (Optimization.Symmetric.realMatrix (matrixQ P σ g x)).IsHermitian :=
      hm.symm ▸ ground_symmetric _ _
    have spec := RationalPSD.spec u hu _ hs
    cases hv : eliminate u (matrixQ P σ g x) with
    | none =>
      rw [hv] at spec
      have hp : (Optimization.Symmetric.realMatrix (matrixQ P σ g x)).PosSemidef := spec
      rw [hm] at hp
      refine ⟨decode_affine σ _,fun e => hrow (.inl e),
        fun e => sub_nonneg.mp (hrow (.inr (.inl e))),fun t => hrow (.inr (.inr t)),?_⟩
      apply cone_of_ground g
      intro y hy
      have hn := hp.dotProduct_mulVec_nonneg y
      rwa [star_trivial,ground_test_of_zero g _ hy] at hn
    | some v =>
      rw [hv] at spec
      have hn : (fun i => (v i : ℝ)) ⬝ᵥ (Optimization.Symmetric.realMatrix (matrixQ P σ g x)) *ᵥ (fun i => (v i : ℝ)) < 0 := spec
      rw [hm,ground_test] at hn
      intro w hw
      exact direction _ _ (witness_affine P σ g v) (witness_cast P σ g c ε hc he v) x w
        (hn.trans_le (hw.psd _))

end ThinTrees.ExecTerminal
