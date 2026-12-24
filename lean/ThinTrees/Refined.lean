module

public import ThinTrees.Descent

@[expose] public section

/-! # Gluing the current families while retaining original edge labels -/

noncomputable section
namespace ThinTrees
open Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

structure Refined (T : Pack G x t) where
  q : ℕ
  site : Fin q → Site n m
  ready : ∀ i, Site.Ready G t (site i)
  rank : ∑ i, (site i).rank = n
  balance : ∀ f : Finset (Fin (n+1)) → ℝ, (∀ v, f {v} = 0) →
    ∑ i, (site i).balance f = - f univ
  subset : ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
    ∑ i, (site i).load w ≤ ∑ e, (T.usage e : ℝ) * w e
  glue : ∀ U : ∀ i, Finset (Fin (site i).ne), (∀ i, U i ∈ (site i).H.trees) →
    ∃ V ∈ G.faceBases x, ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
      (∑ e ∈ V, w e) ≤ ∑ i, (site i).expense (U i) w

namespace Refined

def pool (A : Refined T) : Pool T where
  q := A.q
  nv i := (A.site i).rank
  ne i := (A.site i).ne
  H i := (A.site i).H
  label e := (A.site e.1).label e.2
  subset w hw := by rw [Fintype.sum_sigma]; exact A.subset w hw
  glue := A.glue

theorem size (A : Refined T) : A.q ≤ n := by
  calc
    _ = ∑ _i : Fin A.q, 1 := by simp
    _ ≤ ∑ i, (A.site i).rank := sum_le_sum fun i _ => (A.site i).pos
    _ = n := A.rank

theorem strength (A : Refined T) (ht : 0 < t) :
    A.pool.Strength ((t:ℝ) - 200 * (t:ℝ)^(7/8:ℝ)) := by
  intro i
  exact (A.ready i).strength.mono (le_trans (by linarith only [Site.tau_upper ht])
    (Site.reserve_lower (t := t) (A.site i).pos))

/-- Select a quotient with the smallest guarantee, preserving a
rational witness and a common partition lower bound for trimming. -/
theorem minimum_strength (A : Refined T) (hn : 0 < n) (ht : 0 < t) :
    ∃ r : ℝ, (t:ℝ) - 200 * (t:ℝ)^(7/8:ℝ) ≤ r ∧ r ≤ t ∧ A.pool.Strength r ∧
      Closure.Encoded (t+(n+1)*n) r := by
  choose q hq hs using fun i => (A.ready i).actual
  have hi : (Finset.univ : Finset (Fin A.q)).Nonempty := by
    by_contra! he
    have hh := A.rank
    rw [he,sum_empty] at hh
    omega
  obtain ⟨i,_,hmin⟩ := exists_min_image univ q hi
  refine ⟨q i,?_,(hq i).upper,?_,(hq i).encoded⟩
  · refine le_trans ?_ ((Site.reserve_lower (t := t) (A.site i).pos).trans (hq i).lower)
    linarith only [Site.tau_upper ht]
  intro j
  exact (hs j).mono (hmin j (mem_univ _))

theorem of_initial {k : ℕ} (P : Fin k → Site n m)
    (hP : ∀ i, (P i).Compatible G ∧ (P i).Sparse t ∧ (P i).Strength t)
    (hr : (∑ i, (P i).rank) = n)
    (hb : ∀ f : Finset (Fin (n+1)) → ℝ, (∀ v, f {v} = 0) →
      ∑ i, (P i).balance f = - f univ)
    (hs : ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) → ∑ i, (P i).load w ≤ ∑ e, (T.usage e : ℝ) * w e)
    (hg : ∀ U : ∀ i, Finset (Fin (P i).ne), (∀ i, U i ∈ (P i).H.trees) →
      ∃ V ∈ G.faceBases x, ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
        (∑ e ∈ V, w e) ≤ ∑ i, (P i).expense (U i) w) :
    Nonempty (Refined T) := by
  classical
  have hsize (i) : (P i).rank ≤ n := by
    conv_rhs => rw [← hr]
    exact single_le_sum (f := fun i => (P i).rank) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hready (i) : Site.Ready G t (P i) := by
    have rate := Site.Rate.initial (t := t) (hsize i)
    exact ⟨(hP i).1,(hP i).2.1,(hP i).2.2.mono rate.lower,_,rate,(hP i).2.2⟩
  exact ⟨⟨k,P,hready,hr,hb,hs,hg⟩⟩

set_option maxHeartbeats 800000 in
def expand (D : Refined T) (A : ∀ i, Site.Family G t (D.site i)) : Refined T := by
  classical
  let P := D.site
  let I := Σ i, (A i).Idx
  let Q (j : I) := (A j.1).site j.2
  let e := (Fintype.equivFin I).symm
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

def amend (A : Refined T) (i : Fin A.q) (D : Site.Family G t (A.site i)) (j : Fin A.q) :
    Site.Family G t (A.site j) :=
  if h : i = j then h ▸ D else Site.leaf (A.ready j)

theorem expand_count (A : Refined T) (i : Fin A.q) (D : Site.Family G t (A.site i))
    (hd : Fintype.card D.Idx = 2) : (A.expand (A.amend i D)).q = A.q + 1 := by
  classical
  change Fintype.card (Σ j, (A.amend i D j).Idx) = _
  rw [Fintype.card_sigma]
  have h (j) : Fintype.card (A.amend i D j).Idx = 1 + if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst j
      simp [amend,hd]
    · simp [amend,e,Site.leaf]
  simp [h,sum_add_distrib]

end Refined
end ThinTrees
