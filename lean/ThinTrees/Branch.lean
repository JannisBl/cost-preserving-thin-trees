module

public import ThinTrees.Refined

@[expose] public section
/-! # The two sums in (branch), Section 2.3

A balance identity counts each mixed internal node once as a child and
once as a parent. Mixed leaves are paid for by the quotient cut.
-/

noncomputable section
namespace ThinTrees
open Finset
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

namespace Site
variable (P : Site n m) (s : Fin (n+1) → Bool)

def pureSites (b : Bool) := univ.filter fun i => ∀ v ∈ P.bag i, s v = b
def omitted := (P.pureSites s true ∪ P.pureSites s false)ᶜ
def links := P.between (P.pureSites s true) (P.pureSites s false)
def crossings : ℝ := (P.links s).card
def branchCost (t : ℕ) : ℝ :=
  if 2 ≤ (P.omitted s).card then (t:ℝ) * (P.omitted s).card else 0
def mixed (Y : Finset (Fin (n+1))) : ℝ :=
  if (∀ v ∈ Y, s v = true) ∨ (∀ v ∈ Y, s v = false) then 0 else 1

@[simp] theorem mem_pure {i b} : i ∈ P.pureSites s b ↔ ∀ v ∈ P.bag i, s v = b :=
  mem_filter_univ _

theorem apart (b : Bool) : Disjoint (P.pureSites s b) (P.pureSites s (!b)) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨v,hv⟩ := P.nonempty i
  have := ((P.mem_pure s).mp hi v hv).symm.trans ((P.mem_pure s).mp hj v hv)
  cases b <;> contradiction

theorem between_eq (b : Bool) :
    P.between (P.pureSites s b) (P.pureSites s (!b)) = P.links s := by
  cases b
  · ext; simp only [between, links, mem_filter, Bool.not_false]; tauto
  · rfl

theorem omitted_eq (b : Bool) :
    (P.pureSites s b ∪ P.pureSites s (!b))ᶜ = P.omitted s := by
  cases b
  · simp [omitted, union_comm]
  · rfl

theorem balance_eq :
    P.balance (mixed s) = ((P.omitted s).card : ℝ) - mixed s P.full := by
  have h (i) : mixed s (P.bag i) = if i ∈ P.omitted s then (1:ℝ) else 0 := by
    simp only [mixed, omitted, mem_compl, mem_union, mem_pure, ite_not]
  simp [balance,h]

theorem leaf_cut {q : ℝ} (hs : P.Strength q) (hl : (P.omitted s).card = 0)
    (hm : mixed s P.full ≠ 0) : q ≤ P.crossings s := by
  have hall (i) : i ∈ P.pureSites s true ∨ i ∈ P.pureSites s false := by
    by_contra h
    have hi : i ∈ P.omitted s := mem_compl.mpr (by simpa using h)
    rw [card_eq_zero.mp hl] at hi
    simp at hi
  have hboth (b : Bool) : (P.pureSites s b).Nonempty := by
    by_contra! he
    have hp : ∀ v ∈ P.full, s v = !b := by
      intro v hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      have h := hall i
      cases b <;> simp [he] at h <;> exact h v hi
    apply hm
    unfold mixed
    apply ite_eq_left
    cases b
    · exact Or.inl hp
    · exact Or.inr hp
  let p (i) : Fin 2 := if i ∈ P.pureSites s true then 0 else 1
  have hp : Function.Surjective p := by
    obtain ⟨a,ha⟩ := hboth true
    obtain ⟨b,hb⟩ := hboth false
    have hb' : b ∉ P.pureSites s true := fun h => disjoint_left.mp (P.apart s true) h hb
    intro i
    fin_cases i
    · exact ⟨a, ite_eq_left ha⟩
    · exact ⟨b, ite_eq_right hb'⟩
  have sub : P.H.crossing p ⊆ P.links s := by
    intro e he
    have h := (mem_filter.mp he).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have ha := hall (P.H.src e)
    have hb := hall (P.H.dst e)
    unfold p at h
    split_ifs at h <;> tauto
  simpa [crossings] using (hs 1 p hp).trans (Nat.cast_le.mpr (card_le_card sub))

theorem local_branch (hs : P.Strength ((t:ℝ)/2)) :
    P.branchCost s t ≤ 2 * (t:ℝ) * P.balance (mixed s) + 4 * P.crossings s := by
  rw [balance_eq,branchCost]
  have h0 : 0 ≤ P.crossings s := Nat.cast_nonneg _
  have h1 : mixed s P.full ≤ 1 := by unfold mixed; split <;> norm_num
  have ht : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  split
  · rename_i h
    have hh : 2 ≤ ((P.omitted s).card : ℝ) := by exact_mod_cast h
    nlinarith
  · by_cases h : (P.omitted s).card = 0
    · rw [h,Nat.cast_zero]
      by_cases hm : mixed s P.full = 0
      · rw [hm]; linarith
      nlinarith [P.leaf_cut s hs h hm]
    have hh : 1 ≤ ((P.omitted s).card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

theorem links_le (hc : P.Compatible G) :
    P.crossings s ≤ P.load (incidence (G.cut s)) := by
  have h (e) (he : e ∈ P.links s) : P.label e ∈ G.cut s := by
    obtain ⟨ha,hb⟩ := hc e
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp he).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rw [(P.mem_pure s).mp h₁ _ ha, (P.mem_pure s).mp h₂ _ hb] <;> decide
  calc
    _ = ∑ _e ∈ P.links s, (1:ℝ) := by simp [crossings]
    _ = ∑ e ∈ P.links s, incidence (G.cut s) (P.label e) :=
      sum_congr rfl fun e he => by simp [incidence,h e he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
      unfold incidence; split <;> norm_num

end Site

namespace Refined
variable (A : Refined T) (s : Fin (n+1) → Bool)

theorem links_sum : ∑ i, (A.site i).crossings s ≤ T.load s := by
  have hw (e) : 0 ≤ incidence (G.cut s) e := by unfold incidence; split <;> norm_num
  refine (sum_le_sum fun i _ => (A.site i).links_le s (A.ready i).compat).trans ?_
  simpa [incidence, Pack.load, ← sum_filter] using A.subset _ hw

theorem branch_sum (ht : 200 * (tau t : ℝ) ≤ t) :
    ∑ i, (A.site i).branchCost s t ≤ 4 * T.load s := by
  have h (i) := (A.site i).local_branch s (t := t) ((A.ready i).strength.mono
    (le_trans (by linarith only [ht]) (Site.reserve_lower (t := t) (A.site i).pos)))
  have hv (v) : Site.mixed s {v} = 0 := by cases h : s v <;> simp [Site.mixed,h]
  have hn : 0 ≤ Site.mixed s univ := by unfold Site.mixed; split <;> norm_num
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, A.balance _ hv]
  linarith only [A.links_sum s, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hn]

end Refined
end ThinTrees
