module

public import ThinTrees.FormTimeChosen

@[expose] public section

/-! # Finite arithmetic schedules for the price and matching comparisons

Schedule all trials, including unused ones. A comparison reads the sign
of a rational difference. Each trial can be evaluated independently using
only the entries of the test blocks, the combinatorial lists and the
integer exponents. The inputs produced by earlier trials are the sets
and lists that select the operands of subsequent trials.
-/

namespace ThinTrees.Form.Prices
open Finset Optimization Marked.Instance BinScan
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P} {I : Type}

abbrev PriceJob (P : Pool T) (b : ℕ) :=
  Vertex n × Vertex n ⊕ P.Edge ⊕ P.Edge ⊕ P.Edge × ↥(indices (priceCost n t b))

def priceTrial (R : Data P) (b : ℕ) : PriceJob P b → ℚ
  | .inl (i,j) => distQ R i j
  | .inr (.inl e) => priceQ R e
  | .inr (.inr (.inl e)) => distQ R (src P e) (dst P e) - 2 * priceQ R e
  | .inr (.inr (.inr (e,k))) => priceQ R e - power k

def priceUnit (n t b : ℕ) := distCost n t b + 6*priceCost n t b + 20

theorem Represents.price_trial (h : Represents R Q b) (j : PriceJob P b) :
    Work (input R) (priceUnit n t b) (priceTrial R b j) := by
  rcases j with (⟨u,v⟩|e|e|⟨e,j⟩)
  · exact (h.dist_work u v).mono (by unfold priceUnit; omega)
  · exact (h.price_work e).mono (by unfold priceUnit; omega)
  · exact ((h.dist_work _ _).sub (Work.two.mul (h.price_work e))).mono (by unfold priceUnit; omega)
  exact ((h.price_work e).sub (power_work j.property)).mono (by unfold priceUnit; omega)

def priceJobs (n t b : ℕ) :=
  (n+1)*(n+1) + (t*n + (t*n + t*n*(2*priceCost n t b+1)))

theorem price_jobs (P : Pool T) (b : ℕ) :
    Fintype.card (PriceJob P b) ≤ priceJobs n t b := by
  have := P.edge_count
  simp only [PriceJob,Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,index_count,priceJobs]
  gcongr

/-- Majority comparisons (including radius zero), large mark test,
equality of median radii, score comparison and shift comparison. -/
abbrev MarkJob (I : Type) (D N : ℕ) :=
  I × I × Option ↥(indices D) ⊕ I ⊕ I × I ⊕ I × I ⊕ Fin N × Fin N

def threshold : Option ℤ → ℚ
  | none => 0
  | some j => power j

def trial (R : Data P) (b : ℕ) (u v : I → Vertex n) (k : I → ℤ)
    (B C S : Finset I) (g : Fin B.card → I → I) :
    MarkJob I (distCost n t b) B.card → ℚ
  | .inl (i,j,r) => distQ R (u i) (u j) - threshold (r.map Subtype.val)
  | .inr (.inl i) => 128 * power (k i) - radiusQ R b u B i
  | .inr (.inr (.inl (i,j))) => radiusQ R b u B i - radiusQ R b u B j
  | .inr (.inr (.inr (.inl (i,j)))) =>
    score C (radiusQ R b u B) i - score C (radiusQ R b u B) j
  | .inr (.inr (.inr (.inr (a,c)))) =>
    (∑ i ∈ S, termQ R u v i (g a i)) - ∑ i ∈ S, termQ R u v i (g c i)

def markUnit (N n t b : ℕ) :=
  let D := distCost n t b
  200 + 20*markCost n t b + 2*scoreCost N D + 2*shiftCost N D

variable [Fintype I]

theorem Represents.trial (h : Represents R Q b) (u v : I → Vertex n) {k : I → ℤ}
    (hk : ∀ i, k i ∈ indices (markCost n t b)) (B C S : Finset I) (g : Fin B.card → I → I)
    (j : MarkJob I (distCost n t b) B.card) :
    Work (input R) (markUnit (Fintype.card I) n t b) (trial R b u v k B C S g j) := by
  have hr (i : I) : Work (input R) (5+4*distCost n t b) (radiusQ R b u B i) := median_work
  rcases j with (⟨i,l,r⟩|i|⟨i,l⟩|⟨i,l⟩|⟨a,c⟩)
  · have hs : Work (input R) (5+4*distCost n t b) (threshold (r.map Subtype.val)) := by
      cases r with
      | none => simpa [threshold] using (Work.nat (I := input R) 0).mono (show 0+1 ≤ 5+4*distCost n t b by omega)
      | some j => exact power_work j.property
    exact ((h.dist_work _ _).sub hs).mono (by simp only [markUnit,markCost]; omega)
  · have h128 : Work (input R) 129 128 := by simpa using Work.nat (I := input R) 128
    exact ((h128.mul (power_work (hk i))).sub (hr i)).mono (by simp only [markUnit,markCost]; omega)
  · exact ((hr i).sub (hr l)).mono (by simp only [markUnit,markCost]; omega)
  · exact ((score_work R b u C B i).sub (score_work R b u C B l)).mono
      (by simp only [markUnit]; omega)
  exact ((h.shift_work u v S (g a)).sub (h.shift_work u v S (g c))).mono (by simp only [markUnit]; omega)

def markJobs (N D : ℕ) := N*(N*((2*D+1)+1))+(N+(N*N+(N*N+N*N)))

theorem mark_jobs (B : Finset I) (D : ℕ) :
    Fintype.card (MarkJob I D B.card) ≤ markJobs (Fintype.card I) D := by
  have := card_le_univ B
  simp only [MarkJob,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,Fintype.card_coe,index_count,markJobs]
  gcongr

end ThinTrees.Form.Prices
