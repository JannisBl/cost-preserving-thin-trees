module

public import ThinTrees.SiteBranch
public import ThinTrees.SigningTimePrices

@[expose] public section

/-! # Updating the indexed family and its rates after a split

Retained sites remain in the same relative order. The two children of
the selected index replace it in inner, outer order. The indexing uses
the prefix sums of the one- and two-element blocks.
-/

namespace ThinTrees.Refined
open Site.DenseSearch Finset

variable {n m t K : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} {P : Site n m}

structure Block (G : Graph (n+1) m) (t : ℕ) (P : Site n m) where
  family : Site.Family G t P
  count : ℕ
  index : Fin count ≃ family.Idx
  price : family.Idx → Price
  sound : ∀ i, ∃ q, Tracks (price i) n t (family.site i).rank q ∧ (family.site i).Strength q

def unchanged (v : Prices A) (i : Fin A.q) : Block G t (A.site i) :=
  ⟨Site.leaf (A.ready i),1,finOneEquiv,fun _ => v.atSite i,fun _ => v.sound i⟩

def children (B : Fork G P t K) : Block G t P :=
  ⟨Site.join B.split (Site.leaf B.lr) (Site.leaf B.rr),1+1,
    finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv finOneEquiv),
    Sum.elim (fun _ => B.inner) (fun _ => B.outer),by
      rintro (_|_)
      · exact B.ls
      exact B.rs⟩

def amendOne (v : Prices A) (i : Fin A.q) (B : Fork G (A.site i) t K) (j : Fin A.q) :
    Block G t (A.site j) :=
  if h : i = j then h ▸ children B else unchanged v j

def enumeration (D : Refined T) (B : ∀ i, Block G t (D.site i)) :
    Fin (∑ i, (B i).count) ≃ Σ i, (B i).family.Idx :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun i => (B i).index)

set_option maxHeartbeats 800000 in
def indexedExpand (D : Refined T) (B : ∀ i, Block G t (D.site i)) : Refined T := by
  let A := fun i => (B i).family
  let I := Σ i, (A i).Idx
  let Q (j : I) := (A j.1).site j.2
  let e := D.enumeration B
  have sumQ {M : Type} [AddCommMonoid M] (f : Site n m → M) :
      ∑ j, f (Q (e j)) = ∑ i, ∑ u, f ((A i).site u) :=
    (e.sum_comp (fun j => f (Q j))).trans (Fintype.sum_sigma _)
  refine ⟨_, fun j => Q (e j), fun j => (A (e j).1).ready (e j).2, ?_,?_,?_,?_⟩
  · rw [sumQ Site.rank]
    simpa only [Site.Family.rank] using D.rank
  · intro f hf
    rw [sumQ (fun Y => Y.balance f)]
    simpa only [Site.Family.balance] using D.balance f hf
  · intro w hw
    rw [sumQ (fun Y => Y.load w)]
    exact (sum_le_sum fun i _ => (A i).subset w hw).trans (D.subset w hw)
  · intro U hU
    let B (j : I) := Finset (Fin (Q j).ne)
    let V := (Equiv.piCongrLeft B e) U
    have he (j) : V (e j) = U j := Equiv.piCongrLeft_apply_apply B e U j
    have hv (j : I) : V j ∈ (Q j).H.trees := by
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [he]
      exact hU j
    choose W hW hW' using fun i =>
      (A i).glue (fun u => V ⟨i,u⟩) (fun u => hv ⟨i,u⟩)
    obtain ⟨D,hD,hD'⟩ := D.glue W hW
    refine ⟨D,hD,fun w hw => (hD' w hw).trans ?_⟩
    calc
      _ ≤ ∑ i, ∑ u, (Q ⟨i,u⟩).expense (V ⟨i,u⟩) w :=
        sum_le_sum fun i _ => hW' i w hw
      _ = ∑ j : I, (Q j).expense (V j) w := (Fintype.sum_sigma (fun j : I => (Q j).expense (V j) w)).symm
      _ = _ := by rw [← e.sum_comp (fun j => (Q j).expense (V j) w)]; simp only [he]

def indexedPrices (D : Refined T) (B : ∀ i, Block G t (D.site i)) :
    Prices (D.indexedExpand B) where
  atSite i := (B (D.enumeration B i).1).price (D.enumeration B i).2
  sound i := (B (D.enumeration B i).1).sound (D.enumeration B i).2

theorem indexed_count (v : Prices A) (i : Fin A.q) (B : Fork G (A.site i) t K) :
    (A.indexedExpand (amendOne v i B)).q = A.q+1 := by
  change (∑ j, (amendOne v i B j).count) = _
  have h (j) : (amendOne v i B j).count = 1 + if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst j
      simp [amendOne,children]
    · simp [amendOne,e,unchanged]
  simp [h,sum_add_distrib]

end ThinTrees.Refined
