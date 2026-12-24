module

public import ThinTrees.FormTimeJobs

@[expose] public section

/-! # Polynomial bounds for the rational comparisons in a response

We charge each arithmetic trial at its full budget plus a sign
comparison. The sort is charged for all comparisons in insertion order.
No bound on the running time of an external solver is used here.
-/

namespace ThinTrees.Form.Prices
open Finset Optimization Marked.Instance BinScan

variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P}

def firstCost (P : Pool T) (b : ℕ) :=
  Fintype.card (PriceJob P b) * (priceUnit n t b + 1)

def oneCost {I : Type} [Fintype I] (n t b : ℕ) (B : Finset I) (k : I → ℤ) (L : List I) :=
  (sortCount k L).2 + Fintype.card (MarkJob I (distCost n t b) B.card) *
    (markUnit (Fintype.card I) n t b + 1)

def firstBound (z : ℕ) := priceJobs z z (Refined.testBits z) * (priceUnit z z (Refined.testBits z)+1)

def oneBound (z : ℕ) :=
  let N := 2*(z*z)
  N*N + markJobs N (distCost z z (Refined.testBits z)) * (markUnit N z z (Refined.testBits z)+1)

def responseBound (z : ℕ) := firstBound z + (640000000*z)*(z*oneBound z)

theorem price_poly : Time.Poly (fun z => priceCost z z (Refined.testBits z)) := by
  unfold priceCost diagCost
  repeat' first | exact Refined.testBits_poly | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem dist_poly : Time.Poly (fun z => distCost z z (Refined.testBits z)) := by
  unfold distCost diagCost
  repeat' first | exact Refined.testBits_poly | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem first_poly : Time.Poly firstBound := by
  have a := Time.Poly.id
  have s := a.add (.const 1)
  have e := a.mul a
  have jobs := (s.mul s).add (e.add (e.add (e.mul (((Time.Poly.const 2).mul price_poly).add (.const 1)))))
  have unit := (dist_poly.add ((Time.Poly.const 6).mul price_poly)).add (.const 20)
  exact jobs.mul (unit.add (.const 1))

theorem one_poly : Time.Poly oneBound := by
  have n := (Time.Poly.const 2).mul (Time.Poly.id.mul .id)
  have n₂ := n.mul n
  have nd := (((Time.Poly.const 2).mul dist_poly).add (.const 1)).add (.const 1)
  have jobs := (n.mul (n.mul nd)).add (n.add (n₂.add (n₂.add n₂)))
  have rad := (Time.Poly.const 5).add ((Time.Poly.const 4).mul dist_poly)
  have score := ((n.add (.const 1)).add
    ((Time.Poly.const 2).add ((Time.Poly.const 2).mul (rad.add (.const 1))))).add (.const 1)
  have shift := (Time.Poly.const 1).add (n.mul
    (((((dist_poly.add dist_poly).add (.const 1)).add dist_poly).add (.const 1)).add (.const 1)))
  have mark := (dist_poly.add (.const 2)).add price_poly
  have unit := (((Time.Poly.const 200).add ((Time.Poly.const 20).mul mark)).add
    ((Time.Poly.const 2).mul score)).add ((Time.Poly.const 2).mul shift)
  exact n₂.add (jobs.mul (unit.add (.const 1)))

theorem response_poly : Time.Poly responseBound :=
  first_poly.add (((Time.Poly.const 640000000).mul .id).mul (.mul .id one_poly))

theorem first_bound (P : Pool T) (hn : n ≤ z) (ht : t ≤ z) (hb : b ≤ Refined.testBits z) :
    firstCost P b ≤ firstBound z := by
  have hd : distCost n t b ≤ distCost z z (Refined.testBits z) := by
    unfold distCost diagCost
    gcongr
  have hp : priceCost n t b ≤ priceCost z z (Refined.testBits z) := by
    unfold priceCost diagCost
    gcongr
  refine Nat.mul_le_mul ((price_jobs _ _).trans ?_) ?_
  · unfold priceJobs; gcongr
  unfold priceUnit
  gcongr

theorem one_bound (C : Class P (totalTest Q) (eps T) (w Q)) (hn : n ≤ z) (ht : t ≤ z)
    (hb : b ≤ Refined.testBits z) (B : Finset C.I) (k : C.I → ℤ) (L : List C.I)
    (hL : L.Nodup) : oneCost n t b B k L ≤ oneBound z := by
  have hc := (marks_card P C.M C.marks).trans
    (Nat.mul_le_mul_left 2 (P.edge_count.trans (Nat.mul_le_mul ht hn)))
  have hl := (List.Nodup.length_le_card hL).trans hc
  have hd : distCost n t b ≤ distCost z z (Refined.testBits z) := by
    unfold distCost diagCost
    gcongr
  have hp : priceCost n t b ≤ priceCost z z (Refined.testBits z) := by
    unfold priceCost diagCost
    gcongr
  refine Nat.add_le_add ((sort_spec k L).2.trans (Nat.mul_le_mul hl hl))
    (Nat.mul_le_mul ((mark_jobs _ _).trans ?_) ?_)
  · unfold markJobs; gcongr
  simp only [markUnit,markCost,scoreCost,shiftCost]
  gcongr

/-- The bound includes every mark in every class, with independent
choices of enumerations and bottom lists for each quotient. -/
theorem schedule (A : Classes P (totalTest Q) (eps T) (w Q) 640000000)
    (hn : n ≤ z) (ht : t ≤ z) (hb : b ≤ Refined.testBits z) (hq : P.q ≤ n)
    (B : ∀ j : Fin A.count, Fin P.q → Finset (A.items j).I)
    (k : ∀ j : Fin A.count, (A.items j).I → ℤ)
    (L : ∀ j : Fin A.count, Fin P.q → List (A.items j).I)
    (hL : ∀ j f, (L j f).Nodup) :
    firstCost P b + ∑ j : Fin A.count, ∑ f : Fin P.q,
      oneCost n t b (B j f) (k j) (L j f) ≤ responseBound z := by
  have hf : A.count ≤ 640000000 * gamma t := by exact_mod_cast A.few
  have hg : gamma t ≤ t := by
    rw [← (power_parameters t).1]
    exact (power_limit (by decide) (by decide) _).1
  have hc := hf.trans (Nat.mul_le_mul_left _ (hg.trans ht))
  refine Nat.add_le_add (first_bound P hn ht hb) ?_
  apply le_trans (sum_le_sum (fun j _ => sum_le_sum
    (fun f _ => one_bound (A.items j) hn ht hb (B j f) (k j) (L j f) (hL j f))))
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul hc (Nat.mul_le_mul_right _ (hq.trans hn))

end ThinTrees.Form.Prices
