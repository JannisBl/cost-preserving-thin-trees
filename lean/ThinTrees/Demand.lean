module

public import ThinTrees.TailRoots

@[expose] public section

/-! # Demands and deletion tests, Section 2.4

Orient each forest toward its component roots. There is at most one
outgoing edge of each forest at a site. A single-site deletion changes
a tail to the other endpoint and adds at most t records at any surviving
site.
-/

noncomputable section
namespace ThinTrees.Site
open Finset

variable {n m t N : ℕ} {P : Site n m}

structure Tails (P : Site n m) (t : ℕ) where
  tail : Fin P.ne → Fin (P.rank+1)
  endpoint : ∀ e, tail e = P.H.src e ∨ tail e = P.H.dst e
  bound : ∀ W : Finset (Fin (P.rank+1)), (univ.filter fun e ↦ tail e ∈ W).card ≤ t * W.card

/-- An outgoing link is uniquely identified by its forest and tail. -/
theorem Forests.tails (F : Forests P t) :
    ∃ A : Tails P t, ∀ e, F.Toward e (A.tail e) := by
  obtain ⟨tail,horient,hinj⟩ := F.orientation
  refine ⟨⟨tail,fun e => (horient e).1,fun W => ?_⟩,horient⟩
  have h : Set.MapsTo (fun e => (F.color e,tail e)) ↑(univ.filter fun e => tail e ∈ W)
      ↑((univ : Finset (Fin t)) ×ˢ W) := by
    intro e he
    exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  simpa only [card_product,card_univ,Fintype.card_fin] using
    card_le_card_of_injOn _ h hinj.injOn

theorem tails (hs : P.Sparse t) : Nonempty (Tails P t) := by
  obtain ⟨F⟩ := hs.forests
  obtain ⟨A,_⟩ := F.tails
  exact ⟨A⟩

namespace Tails

variable (A : Tails P t)

def switch (D : Finset (Fin (P.rank+1))) (e : Fin P.ne) :=
  if A.tail e ∈ D then
    if P.H.src e ∈ D then P.H.dst e else P.H.src e
  else A.tail e

lemma switch_end (D : Finset (Fin (P.rank+1))) (e) :
    A.switch D e = P.H.src e ∨ A.switch D e = P.H.dst e := by
  unfold switch
  split
  · split <;> simp
  exact A.endpoint _

lemma switch_alive {D : Finset (Fin (P.rank+1))} (hd : D.card ≤ 1) (e) :
    A.switch D e ∉ D := by
  unfold switch
  split
  · split
    · rename_i hs
      exact fun h ↦ P.proper e (card_le_one.mp hd _ hs _ h)
    assumption
  assumption

lemma switch_bound {D : Finset (Fin (P.rank+1))} (hd : D.card ≤ 1)
    (W : Finset (Fin (P.rank+1))) :
    (univ.filter fun e ↦ A.switch D e ∈ W).card ≤ 2 * t * W.card := by
  by_cases h : W = ∅
  · simp [h]
  have hp := card_pos.mpr (ne_empty_iff_nonempty.mp h)
  have ha : (univ.filter fun e ↦ A.switch D e ∈ W) ⊆
      univ.filter fun e ↦ A.tail e ∈ W ∪ D := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,mem_union.mpr ?_⟩
    by_cases hd : A.tail e ∈ D
    · exact Or.inr hd
    exact Or.inl (by simpa [switch,hd] using (mem_filter.mp he).2)
  refine (card_le_card ha).trans ((A.bound _).trans ?_)
  rw [mul_comm 2 t,mul_assoc]
  exact Nat.mul_le_mul_left _ ((card_union_le _ _).trans (by omega))

end Tails

/-- Two mark labels (true and false) for each demand. -/
structure Demand (P : Site n m) (N : ℕ) where
  record : Fin N × Bool → Fin P.ne
  twice : ∀ e, (univ.filter fun i ↦ record i = e).card ≤ 2

namespace Demand

variable (M : Demand P N) (A : Tails P t) (D : Finset (Fin (P.rank+1)))

def term (i : Fin N) (b : Bool) := A.switch D (M.record (i,b))

def touch (W : Finset (Fin (P.rank+1))) :=
  univ.filter fun i ↦ M.term A D i true ∈ W ∨ M.term A D i false ∈ W

lemma touch_bound (hd : D.card ≤ 1) (W : Finset (Fin (P.rank+1))) :
    (M.touch A D W).card ≤ 4*t*W.card := by
  let E := univ.filter fun e ↦ A.switch D e ∈ W
  let I := univ.filter fun i ↦ M.record i ∈ E
  have ha : M.touch A D W ⊆ I.image Prod.fst := by
    intro i hi
    rcases (mem_filter.mp hi).2 with h | h
    · exact mem_image.mpr ⟨(i,true),mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩
    exact mem_image.mpr ⟨(i,false),mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩
  have hb : I.card ≤ E.card * 2 := by
    have hmap : ∀ i ∈ I, M.record i ∈ E := fun _ hi ↦ (mem_filter.mp hi).2
    have hh : ∑ i ∈ I, (1:ℕ) ≤ ∑ _e ∈ E, (2:ℕ) := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply sum_le_sum
      intro e _
      simpa using (card_le_card (show (I.filter fun i ↦ M.record i = e) ⊆
          univ.filter fun i ↦ M.record i = e by gcongr; exact subset_univ _)).trans (M.twice e)
    simpa using hh
  refine (card_le_card ha).trans (card_image_le.trans (hb.trans ?_))
  have hc : E.card ≤ 2*t*W.card := A.switch_bound hd _
  exact (Nat.mul_le_mul_right 2 hc).trans (by ring_nf; exact le_rfl)

end Demand
end ThinTrees.Site
