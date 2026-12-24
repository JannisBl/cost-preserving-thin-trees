module

public import specialized_le_solomon.Basic

@[expose] public section

/-! A chain of touching old clusters. Its length is the sum of their old
potentials. The construction records a coordinate for each cluster on
the chain and simultaneous bounds for every greedy test function. -/

noncomputable section
namespace ThinTrees.LS.Local
open Finset
open scoped Classical

variable {X I E : Type} {P : Space X} {b : Band P E}
  {c : I → Set X} {s p : Finset I} {m u : I → ℝ} {x y z : X} {i j : I}

/-- A route available to all greedy tests at this scale. -/
def Old (b : Band P E) (x y : X) (r : ℝ) : Prop :=
  P.near x y r ∧ ∀ e ∈ b.edges, |b.g e x - b.g e y| ≤ r

theorem Old.trans {r t : ℝ} (h : Old b x y r) (k : Old b y z t) :
    Old b x z (r + t) :=
  ⟨P.tri h.1 k.1, fun e he => (abs_sub_le _ _ _).trans (add_le_add (h.2 e he) (k.2 e he))⟩

theorem old_cell (b : Band P E) (hd : P.Small (c i) (m i)) (hm : m i ≤ 4*b.μ)
    (hx : x ∈ c i) (hy : y ∈ c i) : Old b x y (m i) :=
  ⟨hd x hx y hy, fun e he => b.lip e he (hd x hx y hy) (by linarith [b.ratio,b.pos])⟩

/-- Positions are measured immediately before each cell. -/
structure Chain (b : Band P E) (c : I → Set X) (m : I → ℝ)
    (x : X) (p : Finset I) (u : I → ℝ) (j : I) : Prop where
  last : j ∈ p
  finish : u j + m j = ∑ i ∈ p, m i
  end_le : ∀ i ∈ p, u i + m i ≤ ∑ k ∈ p, m k
  split : ∀ i ∈ p, ∀ k ∈ p, i ≠ k → u i + m i ≤ u k ∨ u k + m k ≤ u i
  from_start : ∀ i ∈ p, ∀ y ∈ c i, Old b x y (u i + m i)
  segment : ∀ i ∈ p, ∀ k ∈ p, u i ≤ u k → ∀ y ∈ c i, ∀ z ∈ c k,
    Old b y z (u k + m k - u i)

theorem Chain.start (b : Band P E) (hd : P.Small (c i) (m i))
    (hm : m i ≤ 4*b.μ) (hx : x ∈ c i) : Chain b c m x {i} (fun _ => 0) i where
  last := mem_singleton_self _
  finish := by simp
  end_le := by simp
  split := by simp
  from_start := by
    intro k hk y hy
    obtain rfl := mem_singleton.mp hk
    simpa using old_cell b hd hm hx hy
  segment := by
    intro k hk l hl _ y hy z hz
    rw [mem_singleton] at hk hl
    subst k l
    simpa using old_cell b hd hm hy hz

theorem Chain.before_last (h : Chain b c m x p u i)
    (hm : ∀ k ∈ p, b.μ ≤ m k) {k : I} (hk : k ∈ p) : u k ≤ u i := by
  by_cases he : i = k
  · rw [he]
  rcases h.split i h.last k hk he with h'|h'
  · linarith [h.finish, h.end_le k hk, hm k hk, b.pos]
  · linarith [hm k hk, b.pos]

theorem Chain.extend (h : Chain b c m x p u i)
    (hm : ∀ k ∈ p, b.μ ≤ m k)
    (hj : j ∉ p) (hj₁ : m j ≤ 4*b.μ) (hd : P.Small (c j) (m j))
    (ht : touch c i j) :
    ∃ v : I → ℝ, Chain b c m x (insert j p) v j := by
  obtain ⟨q,hqi,hqj⟩ := ht
  let v := Function.update u j (∑ k ∈ p, m k)
  have ve : v j = ∑ k ∈ p, m k := Function.update_self ..
  have vo (k : I) (hk : k ∈ p) : v k = u k :=
    Function.update_of_ne (show k ≠ j by rintro rfl; contradiction) _ _
  have hs := sum_insert hj (f := m)
  have h0 : 0 ≤ m j := P.nonneg (hd q hqj q hqj)
  refine ⟨v,mem_insert_self ..,by rw [ve,hs,add_comm],?_,?_,?_,?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · rw [ve,hs,add_comm]
    · rw [vo k hk,hs]
      linarith [h.end_le k hk]
  · intro k hk0 l hl0 hne
    rcases mem_insert.mp hk0 with rfl|hk <;> rcases mem_insert.mp hl0 with rfl|hl
    · contradiction
    · right; rw [vo l hl,ve]; exact h.end_le l hl
    · left; rw [vo k hk,ve]; exact h.end_le k hk
    · rw [vo k hk,vo l hl]; exact h.split k hk l hl hne
  · intro k hk y hy
    rcases mem_insert.mp hk with rfl|hk
    · rw [ve,← h.finish]
      exact (h.from_start i h.last q hqi).trans (old_cell b hd hj₁ hqj hy)
    · rw [vo k hk]; exact h.from_start k hk y hy
  · intro k hk0 l hl0 hle y hy z hz
    rcases mem_insert.mp hk0 with rfl|hk <;> rcases mem_insert.mp hl0 with rfl|hl
    · rw [add_sub_cancel_left]
      exact old_cell b hd hj₁ hy hz
    · rw [ve,vo l hl] at hle
      linarith [h.end_le l hl,hm l hl,b.pos]
    · rw [ve,vo k hk,← h.finish,add_sub_right_comm]
      exact (h.segment k hk i h.last (h.before_last hm hk) y hy q hqi).trans
        (old_cell b hd hj₁ hqj hz)
    · rw [vo k hk,vo l hl] at hle
      rw [vo k hk,vo l hl]
      exact h.segment k hk l hl hle y hy z hz

/-- Grow the set of reachable cells across a cut. Each witness entirely
inside that set can be extended without repeating a cell. -/
theorem chain_to (b : Band P E) (hc : Linked s c)
    (hm : ∀ i ∈ s, b.μ ≤ m i ∧ m i ≤ 4*b.μ)
    (hd : ∀ i ∈ s, P.Small (c i) (m i)) (hx : x ∈ cells s c) (hj : j ∈ s) :
    ∃ p ⊆ s, ∃ u : I → ℝ, Chain b c m x p u j := by
  let reached (t : Finset I) :=
    t.Nonempty ∧ ∀ k ∈ t, ∃ p ⊆ t, ∃ u : I → ℝ, Chain b c m x p u k
  obtain ⟨i,hi,hxi⟩ := hx
  have he : (s.powerset.filter reached).Nonempty := by
    refine ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
      singleton_nonempty _,?_⟩⟩
    intro k hk
    obtain rfl := mem_singleton.mp hk
    exact ⟨_,Subset.rfl,_,Chain.start b (hd _ hi) (hm _ hi).2 hxi⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image _ Finset.card he
  obtain ⟨ht,hn,hr⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp ht
  by_cases ht' : t = s
  · subst t; exact hr j hj
  obtain ⟨k,hk,l,hl,hlt,hkl⟩ := hc t hts hn ht'
  have hh : reached (insert l t) := by
    refine ⟨insert_nonempty ..,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · obtain ⟨q,hq,v,hv⟩ := hr k hk
      exact ⟨_,insert_subset_insert _ hq,hv.extend
        (fun w hw => (hm _ (hts (hq hw))).1) (fun h => hlt (hq h))
        (hm _ hl).2 (hd _ hl) hkl⟩
    · obtain ⟨q,hq,hv⟩ := hr a ha
      exact ⟨q,hq.trans (subset_insert ..),hv⟩
  exact False.elim ((card_lt_card (ssubset_insert hlt)).not_ge
    (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hl hts),hh⟩)))

end ThinTrees.LS.Local
