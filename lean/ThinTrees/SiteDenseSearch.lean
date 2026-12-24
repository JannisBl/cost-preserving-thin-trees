module

public import ThinTrees.SiteDensePair

@[expose] public section

/-! # Finding a minimal dense set by excluding sites, Section 2.3

One pass suffices. If no dense subset avoids the current vertex, no
dense subset of a later, smaller mask can avoid it either. Retain all
pair answers in order, so the operation count includes unsuccessful
tests and both orders of every pair.
-/

namespace ThinTrees.Site.DenseSearch
open Finset Closure CostLP

variable {n m a b k : ℕ} {G : Graph n m} {q : ℝ}

structure Batch (n m : ℕ) where
  mask : Finset (Fin n)
  result : List (Entry n m)

variable (D : IntegerCut.Solver)

def scan (G : Graph n m) (a b : ℕ) : List (Fin n) → Finset (Fin n) →
    Finset (Fin n) × List (Batch n m)
  | [], S => (S,[])
  | v :: l,S =>
    let T := S.erase v
    let A := answers D G a b T
    let r := scan G a b l (if A.any (accept G a b T) then T else S)
    (r.1,⟨T,A⟩ :: r.2)

theorem scan_spec (hb : 0 < b) (eq : (b:ℝ)*q = a) (l : List (Fin n))
    (S : Finset (Fin n)) (hs : ∃ Y ⊆ S, Dense G q Y) :
    let T := (scan D G a b l S).1
    T ⊆ S ∧ (∃ Y ⊆ T, Dense G q Y) ∧
      ∀ v ∈ l, v ∈ T → ∀ Y ⊆ T, Dense G q Y → v ∈ Y := by
  induction l generalizing S with
  | nil => exact ⟨Subset.refl _, hs, fun v h => (List.not_mem_nil h).elim⟩
  | cons v l ih =>
    let T := S.erase v
    let A := answers D G a b T
    let Z := if A.any (accept G a b T) then T else S
    have step : Z ⊆ S ∧ (∃ Y ⊆ Z, Dense G q Y) ∧
        (v ∈ Z → ∀ Y ⊆ Z, Dense G q Y → v ∈ Y) := by
      unfold Z
      split
      · rename_i h
        exact ⟨erase_subset _ _, (found D hb eq T).mp h,
          fun hv => (notMem_erase _ _ hv).elim⟩
      rename_i h
      refine ⟨Subset.refl _, hs, fun _ Y hy hd => ?_⟩
      by_contra hv
      exact h ((found D hb eq T).mpr ⟨Y,fun w hw =>
        mem_erase.mpr ⟨fun he => hv (he ▸ hw),hy hw⟩,hd⟩)
    obtain ⟨hsub,hex,hreq⟩ := ih Z step.2.1
    refine ⟨hsub.trans step.1,hex,fun u hu hu' Y hy hd => ?_⟩
    rcases List.mem_cons.mp hu with rfl|hu
    · exact step.2.2 (hsub hu') Y (hy.trans hsub) hd
    exact hreq u hu hu' Y hy hd

def search (D : IntegerCut.Solver) (G : Graph n m) (a b : ℕ) (S : Finset (Fin n)) :=
  scan D G a b (List.finRange n) S

theorem minimal (hb : 0 < b) (eq : (b:ℝ)*q = a) {S : Finset (Fin n)}
    (hs : Dense G q S) :
    let Y := (search D G a b S).1
    Y ⊆ S ∧ MinimalDense G q Y := by
  obtain ⟨hsub,⟨Y,hY,hd⟩,hreq⟩ := scan_spec D hb eq (List.finRange n) S
    ⟨S,Subset.refl _,hs⟩
  obtain rfl := Subset.antisymm hY (fun v hv => hreq v (List.mem_finRange v) hv _ hY hd)
  exact ⟨hsub,hd,fun Z hz h => hz.2 (fun v hv =>
    hreq v (List.mem_finRange v) hv Z hz.1 h)⟩

theorem ledger (G : Graph n m) (a b : ℕ) (l : List (Fin n)) (S : Finset (Fin n)) :
    let B := (scan D G a b l S).2
    B.length = l.length ∧ (B.map fun P => P.result.length).sum = l.length*(n*n) ∧
    ∀ P ∈ B, P.result = answers D G a b P.mask := by
  induction l generalizing S with
  | nil => simp [scan]
  | cons v l ih =>
    let T := S.erase v
    let A := answers D G a b T
    obtain ⟨hlen,hcount,hres⟩ := ih (if A.any (accept G a b T) then T else S)
    simp only [scan,List.length_cons,List.map_cons,List.sum_cons,List.mem_cons,Nat.succ_mul]
    refine ⟨congrArg Nat.succ hlen,?_,fun P hp => ?_⟩
    · rw [answers_length,hcount,add_comm]
    rcases hp with rfl|hp
    · rfl
    exact hres P hp

/-- One visit per node and arc of the network. Allow full vertex and
edge scans for each score test, two products, one addition and a
comparison, and one mask erasure scan at the start of each batch. -/
def perCall (n m : ℕ) := (n+m+2) + (3*n+3*m) + n + m + 4

def scans (B : List (Batch n m)) :=
  (B.map fun P => P.result.length * perCall n m + n).sum

theorem scans_eq (B : List (Batch n m)) :
    scans B = (B.map fun P => P.result.length).sum * perCall n m + B.length*n := by
  induction B with
  | nil => simp [scans]
  | cons P B ih =>
    simp only [scans,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [ih,add_mul,Nat.succ_mul]
    omega

structure Measured (G : Graph n m) (a b k : ℕ) (S : Finset (Fin n)) : Prop where
  batches : (search D G a b S).2.length = n
  calls : ((search D G a b S).2.map fun P => P.result.length).sum = n^3
  work : scans (search D G a b S).2 = n^3 * perCall n m + n*n
  inputs : ∀ P ∈ (search D G a b S).2, ∀ e ∈ P.result,
    let H := network G a b P.mask e.1.1 e.1.2
    (∀ i, (H i).2.2 ≤ 2^(k+(m+n+1))) ∧ e.2 = D.solve H ∧
      (∀ C, IntegerCut.value H e.2 ≤ IntegerCut.value H C) ∧
      (a*e.2.1.card ≤ 2^(k+(m+n+1))) ∧
      (b*(G.inside e.2.1).card + a ≤ 2^(k+(m+n+1)))

theorem measured (G : Graph n m) (ha : a ≤ 2^k) (hb : b ≤ 2^k)
    (S : Finset (Fin n)) : Measured D G a b k S := by
  obtain ⟨hl,hc,hg⟩ := ledger D G a b (List.finRange n) S
  rw [List.length_finRange] at hl hc
  rw [show n*(n*n) = n^3 by ring] at hc
  refine ⟨hl,hc,by rw [scans_eq,search,hc,hl],?_⟩
  intro P hp e he
  rw [hg P hp] at he
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  let Y := (D.solve (network G a b P.mask p.1 p.2)).1
  have hy : Y.card ≤ n := by simpa using card_le_univ Y
  have hi : (G.inside Y).card ≤ m := by simpa using card_le_univ (G.inside Y)
  refine ⟨capacity_bound ha hb _ _ _,rfl,D.minimum _,?_,?_⟩
  · exact (Nat.mul_le_mul ha hy).trans (by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ ((show n ≤ m+n+1 by omega).trans Nat.lt_two_pow_self.le))
  · refine (Nat.add_le_add (Nat.mul_le_mul hb hi) ha).trans ?_
    rw [pow_add,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ((show m+1 ≤ m+n+1 by omega).trans Nat.lt_two_pow_self.le)

end ThinTrees.Site.DenseSearch
