module

public import ThinTrees.SigningTimeBound

@[expose] public section

/-! # Uniform size of the exact determinants, comparisons and oracle input -/

noncomputable section
namespace ThinTrees.Bundle
open ThinTrees.Frame Elimination Discrepancy Finset

variable {n m b t k d q N : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {Q : Bundle T b} {L : Matrix (Fin n) (Fin n) ℚ}

lemma op_bound (hn : n ≤ N) (hm : m ≤ N) (ht : t ≤ N) (hb : b ≤ N)
    (hd : d ≤ N) (hq : q ≤ N) : opBound n m t b d q ≤ bound N := by
  refine le_trans ?_ (Nat.le_add_right _ _)
  simp only [opBound,matrixBound,precision,graphicBound]
  gcongr

set_option maxHeartbeats 1000000 in
lemma bit_bound (hn : n ≤ N) (hm : m ≤ N) (ht : t ≤ N) (hb : b ≤ N)
    (hk : k ≤ N) : bitBound n m t b k ≤ bound N := by
  refine le_trans ?_ (Nat.le_add_left _ _)
  simp only [bitBound,precision,inputBits,originalBits,representationBits,dataBits,matrixBits,
    commonBits,weightBits,fuel,factorBits,coeffBits,pivotBits,rowBits,Form.minorBits]
  gcongr

/-- Actual determinant arguments, bisection targets, midpoint comparisons
and entries of the signed rank-one matrices are all covered. -/
structure SmallInputs (Q : Bundle T b) (X : Q.Edge → Fin n ⊕ Q.Coord → Expr)
    (p : ℕ) : Prop where
  determinants (i : Fin Q.q) (w : Weights (Q.ne i)) :
    w ∈ batches (Q.H i) b (fuel (Q.ne i) b) 1 →
    Sized p (detQ (Q.H i) w) ∧ ∀ e, Sized p (detQ (Q.H i) (change b w e))
  weights (i : Fin Q.q) (e : Fin (Q.ne i)) : Sized p (Frame.weights (Q.H i) b e)
  targets (e i) : Sized p ((X e i).a^2 * (X e i).r)
  comparisons (e i) (j : ℕ) :
    j ≤ digits b (Fintype.card Q.Edge) (Fintype.card (Fin n ⊕ Q.Coord)) →
    let a := bracket ((X e i).a^2 * (X e i).r) j
    Sized p (((a.1+a.2)/2)^2)
  entries (e i j) : Sized p (query X b e i * query X b e j)

theorem small_inputs (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (hL : Form.Height k (castM L)) (hk : bitBound n m t b k ≤ N) :
    Q.SmallInputs (request h ht hb) N := by
  obtain ⟨_,_,hu,ha,he⟩ := request_size h ht hb hL
  have h₁ : 3*inputBits n m t b k ≤ N := by
    simp only [bitBound] at hk; omega
  have h₂ : 2*(precision n m t b + 2) ≤ N := by
    simp only [bitBound] at hk; omega
  have h₃ : Form.minorBits (m*t) (dataBits (m*t) (m*t) b) ≤ N := by
    simp only [bitBound] at hk; omega
  have h₄ : weightBits (m*t) b ≤ N := by
    simp only [bitBound] at hk; omega
  refine ⟨?_,?_,fun e i => (ha e i).mono h₁,?_,fun e i j =>
    (he e i j).mono ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hu _)).trans h₂)⟩
  · intro i w hw
    obtain ⟨hx,hy⟩ := (frame_cost (Q.H i) b).2.1 w hw
    have hm := Q.quotient_le i
    have hn := (Q.vertex_le hb i).trans hm
    have hle : Form.minorBits (Q.nv i) (dataBits (Q.nv i) (Q.ne i) b) ≤ N := by
      refine le_trans ?_ h₃
      simp only [Form.minorBits,dataBits,matrixBits,commonBits,weightBits,fuel]
      gcongr
    exact ⟨hx.mono hle,fun e => (hy e).mono hle⟩
  · intro i e
    refine ((frame_cost (Q.H i) b).2.2.1 e).mono (le_trans ?_ h₄)
    have := Q.quotient_le i
    unfold weightBits fuel
    gcongr
  intro e i j hj
  exact (comparison_bits _ j).mono
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (hj.trans hu) _)).trans h₂)

end ThinTrees.Bundle
