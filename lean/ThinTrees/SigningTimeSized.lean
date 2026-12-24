module

public import ThinTrees.SigningTimeBits
public import ThinTrees.SizedAuxiliary

@[expose] public section

/-! # Quantitative Section 2.2 implication

The only parameter from the auxiliary form is the bit bound for L.
The integer minimization query bound is uniform over quotient graphs.
The matrix solver, rank minimizers, and face independence oracle may all
be fixed independently of any real-valued error bounds in the proof.
-/

noncomputable section
namespace ThinTrees
open Filter Frame.Elimination MoveSearch Discrepancy

def repackBound (width queries : ℕ → ℕ) (z : ℕ) :=
  Bundle.bound (z + width z + queries z)

theorem repackBound_poly {width queries : ℕ → ℕ}
    (W : Time.Poly width) (J : Time.Poly queries) : Time.Poly (repackBound width queries) :=
  Bundle.bound_poly.comp ((Time.Poly.id.add W).add J)

namespace Bundle

variable {n m b t k q : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {Q : Bundle T b} {L : Matrix (Fin n) (Fin n) ℚ}

theorem matrix_on_grid {X : Matrix (Fin n) (Fin n) ℝ} (h : Form.Height k X) :
    ∃ A : Matrix (Fin n) (Fin n) ℚ, X = castM A := by
  obtain ⟨d,hd,_,hg,_⟩ := h
  choose Z hz using hg
  refine ⟨Matrix.of (fun i j => (Z i j : ℚ) / d),?_⟩
  ext i j
  simp only [castM,Matrix.map_apply,Matrix.of_apply,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_natCast]
  rw [eq_div_iff (by positivity),mul_comm]
  exact hz _ _

/-- A certificate for the actual output and oracle transcript bounds. -/
def BoundedStep (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (S : Signer Q.Edge (Fin n ⊕ Q.Coord)) (o : Q.Solvers q)
    (test : Subsets m → Bool) (p : ℕ) (u : ℝ) : Prop :=
  let A := chosen h ht hb S
  let r := Q.largest o A
  Q.SmallInputs (request h ht hb) p ∧ Q.operations o A r test ≤ p ∧
  0 < r ∧ 2*r ≤ t ∧ (1/2-u)*t ≤ r ∧
  ∃ U : Pack G x r, (∀ j, (U j).val = (repackPlan h ht hb S o j).run test) ∧
    ∀ s, U.load s ≤ (1/2+u)*T.load s

theorem bounded_step {width queries : ℕ → ℕ} (W : Time.Poly width)
    (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (hL : Form.Height (width (n+t)) (castM L)) (hd : Q.q ≤ n)
    (S : Signer Q.Edge (Fin n ⊕ Q.Coord)) (o : Q.Solvers q)
    (hq : q ≤ queries (n+m+t)) {test : Subsets m → Bool}
    (hTest : Correct (G.faceBases x) test) {K : ℝ}
    (hK : 0 ≤ K) (hbt : b ≤ t) (hl : (t:ℝ) - K*(t:ℝ)^(7/8:ℝ) ≤ b)
    (hsmall : (2300+K)*rate t ≤ 1/4) :
    BoundedStep h ht hb S o test (repackBound width queries (n+m+t)) ((2300+K)*rate t) := by
  obtain ⟨hr,hr',hlo,hc,_,ho⟩ := repack_spec h ht hb S o hTest hK hbt hl hsmall
  let N := n+m+t + width (n+m+t) + queries (n+m+t)
  have hn : n ≤ N := by unfold N; omega
  have hm : m ≤ N := by unfold N; omega
  have ht' : t ≤ N := by unfold N; omega
  have hk : width (n+t) ≤ N :=
    le_trans (W.mono (by omega : n+t ≤ n+m+t)) (by unfold N; omega)
  have hq' : q ≤ N := by unfold N; omega
  have hsize := bit_bound hn hm ht' (hbt.trans ht') hk
  have hcount := op_bound hn hm ht' (hbt.trans ht') (hd.trans hn) hq'
  exact ⟨small_inputs h ht hb hL hsize,
    (Q.operations_le o _ test hb (by omega) hc).trans hcount,hr,hr',hlo,ho⟩

end Bundle

def SizedRepacking (width queries : ℕ → ℕ) : Prop :=
  ∃ (K : ℕ) (A : ℝ), 1 ≤ K ∧ 0 ≤ A ∧
  ∀ {n m : ℕ} (G : Graph (n+1) m) (x : EdgeVec m), x ∈ G.poly →
  ∀ t, K < t → ∀ T : Pack G x t,
  ∃ (b : ℕ) (Q : Bundle T b) (L : Matrix (Fin n) (Fin n) ℚ)
    (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b),
    b ≤ t ∧ Q.q ≤ n ∧ Form.Height (width (n+t)) (castM L) ∧ A*rate t ≤ 1/4 ∧
    ∀ (S : Signer Q.Edge (Fin n ⊕ Q.Coord)) {q : ℕ} (o : Q.Solvers q),
      q ≤ queries (n+m+t) → ∀ test, Correct (G.faceBases x) test →
      Bundle.BoundedStep h ht hb S o test (repackBound width queries (n+m+t)) (A*rate t)

theorem sized_repack {width queries : ℕ → ℕ} (W : Time.Poly width) (J : Time.Poly queries)
    (hf : SizedAuxiliary width) :
    Time.Poly (repackBound width queries) ∧ SizedRepacking width queries := by
  refine ⟨repackBound_poly W J,?_⟩
  obtain ⟨K,hK,hform⟩ := hf
  have hsmall : ∀ᶠ t : ℕ in atTop, (2300+K)*rate t ≤ 1/4 := by
    exact (tendsto_const_nhds.mul rate_limit).eventually (ge_mem_nhds
      (show (2300+K)*0 < 1/4 by norm_num))
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 (hform.and hsmall)
  refine ⟨t₀+1,2300+K,by omega,by positivity,?_⟩
  intro n m G x hx t ht T
  obtain ⟨h,hsmall⟩ := h₀ t (by omega)
  obtain ⟨b,hbt,hl,Q,L,hd,hL,hc⟩ := h G x hx T
  have ht0 : 0 < t := by omega
  have ht' : (0:ℝ) < t := by exact_mod_cast ht0
  obtain ⟨hr,_,_,_,hp⟩ := rate_bounds ht0
  have htb : (t:ℝ)/2 ≤ b := by
    linarith only [hl,ht',mul_le_mul_of_nonneg_left hp hK,
      mul_le_mul_of_nonneg_right hsmall ht'.le,mul_nonneg hr ht'.le]
  have hb : 1 ≤ b := Nat.cast_pos.mp (show (0:ℝ) < b by linarith)
  obtain ⟨L',rfl⟩ := Bundle.matrix_on_grid hL
  refine ⟨b,Q,L',hc,ht0,hb,hbt,hd,hL,hsmall,?_⟩
  exact fun S _ o hq _ test =>
    Bundle.bounded_step W hc ht0 hb hL hd S o hq test hK hbt hl hsmall

end ThinTrees
