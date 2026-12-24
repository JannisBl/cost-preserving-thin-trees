module

public import ThinTrees.ClosureNetwork
public import ThinTrees.ProductRank

@[expose] public section

/-! # Forced triples for tight sets and forced pairs for dense sets -/

noncomputable section
namespace ThinTrees.Closure
open Finset

variable {n m : ℕ}

/-- Any minimum cut solver can be used, without a tie-breaking rule. -/
structure Solver (n m : ℕ) where
  solve : Network n m → Cut n m
  minimum : ∀ N : Network n m, N.Minimum (solve N)

theorem solver_exists (n m : ℕ) : Nonempty (Solver n m) :=
  ⟨⟨fun N ↦ N.minimum_exists.choose,fun N ↦ N.minimum_exists.choose_spec⟩⟩

def triple (G : Graph n m) (x : EdgeVec m) (a b c : Fin n) : Network n m :=
  ⟨G,x,1,{a,b},{c}⟩

def pair (G : Graph n m) (q : ℝ) (S : Finset (Fin n)) (a b : Fin n) : Network n m :=
  ⟨G,fun _ ↦ 1,q,{a,b},Sᶜ⟩

lemma triple_allowed (G : Graph n m) (x : EdgeVec m) (a b c : Fin n) (W : Finset (Fin n)) :
    (triple G x a b c).allowed W ↔ a ∈ W ∧ b ∈ W ∧ c ∉ W := by
  simp [triple,Network.allowed,disjoint_left,Finset.subset_iff]
  grind

lemma pair_allowed (G : Graph n m) (q : ℝ) (S : Finset (Fin n)) (a b : Fin n)
    (W : Finset (Fin n)) : (pair G q S a b).allowed W ↔ a ∈ W ∧ b ∈ W ∧ W ⊆ S := by
  simp [pair,Network.allowed,disjoint_left,Finset.subset_iff]
  grind

def Dense (G : Graph n m) (q : ℝ) (Y : Finset (Fin n)) : Prop :=
  2 ≤ Y.card ∧ q * ((Y.card:ℝ)-1) ≤ ((G.inside Y).card:ℝ)

lemma pair_score (G : Graph n m) (q : ℝ) (S : Finset (Fin n)) (a b : Fin n)
    (W : Finset (Fin n)) : -q ≤ (pair G q S a b).objective W ↔
    q * ((W.card:ℝ)-1) ≤ ((G.inside W).card:ℝ) := by
  simp [Network.objective,pair]
  constructor <;> intro h <;> linarith

namespace Solver
variable (L : Solver n m) {G : Graph n m} {x : EdgeVec m}
  {q : ℝ} {S : Finset (Fin n)}

def tightTest (G : Graph n m) (x : EdgeVec m) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (triple G x a b c).objective (L.solve (triple G x a b c)).1 = -1

lemma tight_iff (hn : 0 < n) (hx : x ∈ G.poly) :
    L.tightTest G x ↔ ∃ W, Decomposition.Tight G x W := by
  have good (a b c : Fin n) (hac : a ≠ c) (hbc : b ≠ c) :=
    (triple G x a b c).optimum (G.nonneg hx) (show (0:ℝ) ≤ 1 by norm_num)
      (by simp [triple,hac.symm,hbc.symm]) (L.minimum _)
  constructor
  · rintro ⟨a,b,c,hab,hac,hbc,h⟩
    let W := (L.solve (triple G x a b c)).1
    obtain ⟨ha,hb,hc⟩ := (triple_allowed G x a b c W).mp (good a b c hac hbc).1
    have h2 : 2 ≤ W.card := one_lt_card.mpr ⟨a,ha,b,hb,hab⟩
    have hlt : W.card < n := by
      have hh : W ⊂ univ := ⟨subset_univ _,fun h ↦ hc (h (mem_univ _))⟩
      simpa using card_lt_card hh
    refine ⟨W,h2,hlt,?_⟩
    change (∑ e ∈ G.inside W, x e) - 1 * (W.card:ℝ) = -1 at h
    linarith
  rintro ⟨W,h2,hlt,h⟩
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h2
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card (s := W) (t := univ)
    (by simpa using hlt)
  have hac : a ≠ c := fun he ↦ hc (he ▸ ha)
  have hbc : b ≠ c := fun he ↦ hc (he ▸ hb)
  let N := triple G x a b c
  let V := (L.solve N).1
  obtain ⟨hv,hm⟩ := good a b c hac hbc
  have hne : V.Nonempty := ⟨a,((triple_allowed G x a b c V).mp hv).1⟩
  have hlo : N.objective W ≤ N.objective V := hm W
    ((triple_allowed G x a b c W).mpr ⟨ha,hb,hc⟩)
  refine ⟨a,b,c,hab,hac,hbc,?_⟩
  change N.objective V = -1
  have hhi := Graph.poly_rank hn hx V hne
  simp only [N,triple,Network.objective] at hlo ⊢
  linarith

def pairTest (G : Graph n m) (q : ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
    -q ≤ (pair G q S a b).objective (L.solve (pair G q S a b)).1

lemma pair_iff (hq : 0 ≤ q) :
    L.pairTest G q S ↔ ∃ Y ⊆ S, Dense G q Y := by
  have good (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S) :=
    (pair G q S a b).optimum (fun _ ↦ by simp [pair]) hq
      (by simp [pair,ha,hb]) (L.minimum _)
  constructor
  · rintro ⟨a,ha,b,hb,hab,h⟩
    let Y := (L.solve (pair G q S a b)).1
    obtain ⟨ha',hb',hsub⟩ := (pair_allowed G q S a b Y).mp (good a b ha hb).1
    exact ⟨Y,hsub,one_lt_card.mpr ⟨a,ha',b,hb',hab⟩,(pair_score _ _ _ _ _ _).mp h⟩
  rintro ⟨Y,hY,h2,h⟩
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h2
  exact ⟨a,hY ha,b,hY hb,hab,((pair_score G q S a b Y).mpr h).trans
    ((good a b (hY ha) (hY hb)).2 Y ((pair_allowed _ _ _ _ _ _).mpr ⟨ha,hb,hY⟩))⟩

end Solver
end ThinTrees.Closure
