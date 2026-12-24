module

public import ThinTrees.FormTimeCenterTime

@[expose] public section

/-! # Rational center and matching procedure for Section 2

Only the proof evaluates radii or trace expressions in the reals.
The algorithm gets the rational blocks and an enumeration of records.
The output classes are built from the records actually found by the
greedy procedures. Ties in the sort and in the two maximizations can
be resolved according to the chosen enumerations.
-/

noncomputable section
namespace ThinTrees.Form.Prices.Center
open Tour Finset Optimization BinScan
open scoped Classical

variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P} {L : List P.Edge}

/-- The mark exponents are read directly from the indices of the kept
vertices, including their original dyadic scales. -/
theorem chosen (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) (c : Fin (quotaQ t)) :
    let C := makeClass h ht hn hd hQ hl c
    let W := C.geom.selection
    let k : C.I → ℤ := fun i : ↥(kept R b ht c) => i.val.1
    (∀ i, C.M.r i = rad (k i) ∧ k i ∈ indices (markCost n t b)) ∧
    ∀ f, chosenQ R b C.M.x C.M.y k (W.groups.top f) (W.groups.bot f) (W.S f) (W.g f) := by
  intro C W k
  have hk (i : C.I) : C.M.r i = rad (k i) := rfl
  refine ⟨fun i => ⟨hk i,?_⟩,fun f => (h.chosen C.metric C.geom hk W.groups f _ _).mpr
    (W.selected f)⟩
  change ↥(kept R b ht c) at i
  have hj := power_bound R (mem_sigma.mp i.property).1
  change i.val.1 ∈ indices (markCost n t b)
  rw [indices,mem_Icc,markCost]
  rw [indices,mem_Icc] at hj
  omega

def allCost (R : Data P) (b : ℕ) (L : List P.Edge)
    (A : Classes P (totalTest Q) (eps T) (w Q) 640000000)
    (k : ∀ j, (A.items j).I → ℤ) :=
  firstCost P b + (∑ j : Fin A.count, ∑ f : Fin P.q,
    oneCost n t b ((A.items j).geom.selection.groups.bot f) (k j)
      ((A.items j).M.fiber f).toList) +
    ∑ j ∈ active R b, scaleCost R b L j

def totalBound (z : ℕ) := responseBound z + bound z

theorem total_poly : Time.Poly totalBound := response_poly.add poly

theorem all_bound (R : Data P) (b : ℕ) (hd : L.Nodup)
    (A : Classes P (totalTest Q) (eps T) (w Q) 640000000)
    (k : ∀ j, (A.items j).I → ℤ) (hn : n ≤ z) (ht : t ≤ z)
    (hb : b ≤ Refined.testBits z) (hq : P.q ≤ n) :
    allCost R b L A k ≤ totalBound z :=
  Nat.add_le_add (schedule A hn ht hb hq
    (fun j => (A.items j).geom.selection.groups.bot) k
    (fun j f => ((A.items j).M.fiber f).toList) (fun _ _ => nodup_toList _))
    (aggregate R hd hn ht hb)

/-- A uniform exponent bounds all scheduled comparison trials and
inspection counts, before any graph, normalized test, or order of
records has been chosen. -/
theorem algorithm :
    ∃ p : ℕ, ∀ {n m t z b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
      {P : Pool T} {Q : Blocks P} (hn : 0 < n) (ht : 0 < t), n ≤ z → t ≤ z → P.q ≤ n →
      ∀ hQ : Test Q, (∀ k, Height b (Q k)) → b ≤ Refined.testBits z →
      ∀ htri : Triangle (totalTest Q) (eps T),
      ∃ R : Data P, ∃ h : Represents R Q b,
      highQ R = high Q ∧ Bins Q (binsQ R b) ∧
      (∀ j : PriceJob P b, Work (input R) (priceUnit n t b) (priceTrial R b j)) ∧
      (∀ j ∈ active R b, ∀ i, Work (input R) (unit n t b) (value R j i)) ∧
      ∀ L : List P.Edge, L.Nodup → ∀ hl : ∀ e, e ∈ L,
        let A := classes h ht hn (metric hQ hn ht htri) hQ hl
        ∃ k : ∀ c, (A.items c).I → ℤ, allCost R b L A k ≤ (z+2)^p ∧
        (∀ c, let C := A.items c
              let W := C.geom.selection
              (∀ i, C.M.r i = rad (k c i) ∧ k c i ∈ indices (markCost n t b)) ∧
              ∀ f, chosenQ R b C.M.x C.M.y (k c) (W.groups.top f)
                (W.groups.bot f) (W.S f) (W.g f)) := by
  obtain ⟨p,hp⟩ := total_poly.power_bound
  refine ⟨p,?_⟩
  intro n m t z b G x T P Q hn ht hn' ht' hq hQ hB hb htri
  obtain ⟨R,h⟩ := represent hB
  have hd := metric hQ hn ht htri
  refine ⟨R,h,h.high,h.bins hd,h.price_trial,fun _ hj => matrix_entry h hj,?_⟩
  intro L hL hl
  let A := classes h ht hn hd hQ hl
  let k : ∀ c, (A.items c).I → ℤ :=
    fun c => fun i : ↥(kept R b ht c) => i.val.1
  exact ⟨k,(all_bound R b hL A k hn' ht' hb hq).trans (hp z),chosen h ht hn hd hQ hl⟩

end ThinTrees.Form.Prices.Center
