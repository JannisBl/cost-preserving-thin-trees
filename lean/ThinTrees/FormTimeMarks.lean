module

public import ThinTrees.FormTimeSelection

@[expose] public section

/-! # Sorting the marks and bounding their integer exponents

Sorting a fiber by its dyadic exponents gives an admissible top half
without considering subsets. The price bound supplies the largest
exponent. The perturbation makes the distance of the two endpoints of
each mark positive, giving a lower bound via the shortness condition.
-/

namespace ThinTrees.Form.Prices
open Finset Optimization Marked.Instance BinScan
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P}
  {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
  {M : Marked.Instance I F V}

abbrev earlier (k : I → ℤ) (i j : I) : Prop := k j ≤ k i

def insertCount (k : I → ℤ) (i : I) : List I → List I × ℕ
  | [] => ([i],0)
  | j :: L =>
    if earlier k i j then (i :: j :: L,1)
    else let a := insertCount k i L; (j :: a.1, a.2+1)

def sortCount (k : I → ℤ) : List I → List I × ℕ
  | [] => ([],0)
  | i :: L =>
    let a := sortCount k L
    let c := insertCount k i a.1
    (c.1,a.2+c.2)

omit [Fintype I] [DecidableEq I] in
theorem insert_spec (k : I → ℤ) (i : I) (L : List I) :
    (insertCount k i L).1 = List.orderedInsert (earlier k) i L ∧
    (insertCount k i L).2 ≤ L.length := by
  induction L with
  | nil => simp [insertCount]
  | cons j L ih =>
    rw [insertCount,List.orderedInsert_cons]
    split <;> simp [ih.1,ih.2]

omit [Fintype I] [DecidableEq I] in
theorem sort_spec (k : I → ℤ) (L : List I) :
    (sortCount k L).1 = List.insertionSort (earlier k) L ∧
    (sortCount k L).2 ≤ L.length * L.length := by
  induction L with
  | nil => simp [sortCount]
  | cons i L ih =>
    simp only [sortCount,List.insertionSort_cons,List.length_cons,ih.1]
    have hh := insert_spec k i (List.insertionSort (earlier k) L)
    rw [List.length_insertionSort] at hh
    exact ⟨hh.1, (Nat.add_le_add ih.2 hh.2).trans (by nlinarith)⟩

def sortedTop (L : List I) (k : I → ℤ) :=
  ((List.insertionSort (earlier k) L).take (L.length/2)).toFinset

/-- The enumeration of each fiber can be arbitrary. Equal exponents may
therefore be kept on either side of the partition. -/
def topBySort (k : I → ℤ) (hk : ∀ i, M.r i = rad (k i))
    (L : F → List I) (hl : ∀ f, (L f).Nodup) (he : ∀ f, (L f).toFinset = M.fiber f) :
    Top M where
  top f := sortedTop (L f) k
  sub f := by
    intro i hi
    rw [← he,List.mem_toFinset]
    exact (List.mem_insertionSort (earlier k)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  card f := by
    have hd := (List.perm_insertionSort (earlier k) (L f)).nodup_iff.mpr (hl f)
    rw [sortedTop,List.toFinset_card_of_nodup (hd.sublist (List.take_sublist _ _)),
      List.length_take,List.length_insertionSort,min_eq_left (Nat.div_le_self _ _),
      ← he,List.toFinset_card_of_nodup (hl f)]
  largest f i hi j hj := by
    let l := List.insertionSort (earlier k) (L f)
    let : Std.Total (earlier k) := ⟨fun i j => le_total _ _⟩
    let : IsTrans I (earlier k) := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
    have hp : List.Pairwise (earlier k) l := List.pairwise_insertionSort _ _
    rw [← List.take_append_drop ((L f).length/2) l,List.pairwise_append] at hp
    obtain ⟨hj,hnot⟩ := mem_sdiff.mp hj
    rw [← he,List.mem_toFinset] at hj
    have hj' : j ∈ l := (List.mem_insertionSort (earlier k)).mpr hj
    rw [← List.take_append_drop ((L f).length/2) l,List.mem_append] at hj'
    have hs := hp.2.2 i (List.mem_toFinset.mp hi) j
      (hj'.resolve_left (fun h => hnot (List.mem_toFinset.mpr h)))
    have hr : k j ≤ k i := hs
    rw [hk,hk,← power_eq,← power_eq]
    exact_mod_cast power_mono.monotone hr

def markCost (n t b : ℕ) := distCost n t b + 2 + priceCost n t b

theorem Represents.marks (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n)
    (hQ : Test Q) (C : Class P (totalTest Q) (eps T) (w Q)) :
    ∃ k : C.I → ℤ, ∀ i, C.M.r i = rad (k i) ∧ k i ∈ indices (markCost n t b) := by
  choose k hk using C.geom.dyadic
  refine ⟨k,fun i => ⟨hk i,?_⟩⟩
  have hlo : -(distCost n t b:ℤ) ≤ k i + 2 := by
    have hne := C.distinct i
    have hp : 0 < d Q (C.M.x i) (C.M.y i) := by
      rw [d,dist,ite_eq_right hne]
      exact add_pos_of_nonneg_of_pos (dist₀_nn (test_total hQ).1 _ _) (eps_pos _ hn ht)
    have hh := C.geom.short i
    rw [C.metric,hk] at hh
    change d Q _ _ ≤ 4 * rad (k i) at hh
    rw [← power_eq,← h.distance] at hh
    rw [← h.distance] at hp
    have hh' : distQ R (C.M.x i) (C.M.y i) ≤ 4 * power (k i) := by exact_mod_cast hh
    have hstart := (BinScan.range (h.dist_work _ _).bits
      (show 0 < distQ R (C.M.x i) (C.M.y i) by exact_mod_cast hp)).1
    apply power_mono.le_iff_le.mp
    rw [show k i + 2 = k i+1+1 by omega,power_step,power_step]
    linarith
  have hhi : k i ≤ (priceCost n t b:ℤ) := by
    have hu := C.radius i
    rw [highest] at hu
    split at hu
    · rename_i he
      obtain ⟨e,_,heq⟩ := exists_mem_eq_sup' he (w Q)
      rw [heq,hk] at hu
      change rad (k i) ≤ _ at hu
      rw [← power_eq,← h.price] at hu
      have hr : power (k i) ≤ priceQ R e := by exact_mod_cast hu
      apply power_mono.le_iff_le.mp
      exact hr.trans ((BinScan.range (h.price_work e).bits ((power_pos _).trans_le hr)).2)
    exact ((C.geom.r_pos i).not_ge hu).elim
  rw [indices,mem_Icc,markCost]
  omega

end ThinTrees.Form.Prices
