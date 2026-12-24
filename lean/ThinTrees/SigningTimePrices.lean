module

public import ThinTrees.SigningTimeSitesCost
public import ThinTrees.SiteDenseRate

@[expose] public section

/-! # Stored integer strength data for the actual sites -/

noncomputable section
namespace ThinTrees.Refined
open Site.DenseSearch Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

structure Prices (A : Refined T) where
  atSite : Fin A.q → Price
  sound : ∀ i, ∃ q, Tracks (atSite i) n t (A.site i).rank q ∧ (A.site i).Strength q

/-- This fallback is only for a proof that starts from abstract Ready
certificates rather than passing through the site construction. -/
theorem prices_exist (A : Refined T) : Nonempty (Prices A) := by
  have he (i : Fin A.q) : ∃ p : Price, ∃ q, Tracks p n t (A.site i).rank q ∧
      (A.site i).Strength q := by
    obtain ⟨q,hq,hs⟩ := (A.ready i).actual
    obtain ⟨a,b,hb,hle,ha⟩ := hq.digits
    exact ⟨⟨a,b⟩,q,⟨hq,hb,hle,ha⟩,hs⟩
  choose p hp using he
  exact ⟨⟨p,hp⟩⟩

def firstPrices (T : Pack G x t) (ht : 0 < t)
    (H : Site.Numbered t G (Site.Bags.singletons n) G (Marginal.real (average T))) :
    Prices (ofNumbered T ht H) where
  atSite _ := Site.DenseSearch.initial t
  sound i := by
    let A := ofNumbered T ht H
    have hr : (A.site i).rank ≤ n := by
      conv_rhs => rw [← A.rank]
      exact single_le_sum (f := fun i => (A.site i).rank) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact ⟨t,Tracks.start hr,(H.family.valid (H.index i)).2.2⟩

def initialPrices (D : CostLP.IntegerCut.Solver) (T : Pack G x t)
    (hn : 0 < n) (ht : 0 < t) : Prices (initial D T hn ht) :=
  firstPrices T ht (initialStage D T hn ht).value

namespace Prices
variable {A : Refined T} (v : Prices A)

theorem size (i : Fin A.q) :
    (v.atSite i).num ≤ 2^digits n t ∧ (v.atSite i).den ≤ 2^digits n t := by
  obtain ⟨_,h,_⟩ := v.sound i
  exact h.size

def floor (i : Fin A.q) := (v.atSite i).num / (v.atSite i).den

theorem floor_spec (ht : 0 < t) (i : Fin A.q) :
    (t:ℝ) - 200*(t:ℝ)^(7/8:ℝ) < v.floor i + (1:ℝ) ∧ v.floor i ≤ t ∧
      (A.site i).Strength (v.floor i) := by
  obtain ⟨r,hr,hs⟩ := v.sound i
  have hp := hr.pos
  have he : ⌊r⌋₊ = v.floor i := by
    rw [(eq_div_iff (by positivity : (0:ℝ) < (v.atSite i).den).ne').mpr
      ((mul_comm _ _).trans hr.eq), Nat.floor_div_natCast,Nat.floor_natCast]
    rfl
  rw [← he]
  have hle := Nat.floor_le hr.rate.nonnegative
  have hl : (t:ℝ) - 200*(t:ℝ)^(7/8:ℝ) ≤ r := by
    apply le_trans _ ((Site.reserve_lower (t := t) (A.site i).pos).trans hr.rate.lower)
    linarith only [Site.tau_upper ht]
  exact ⟨hl.trans_lt (Nat.lt_floor_add_one _),Nat.cast_le.mp (hle.trans hr.rate.upper),hs.mono hle⟩

theorem inhabited (A : Refined T) (hn : 0 < n) : (univ : Finset (Fin A.q)).Nonempty := by
  by_contra! h
  have hh := A.rank
  rw [h,sum_empty] at hh
  omega

def lowest (hn : 0 < n) := univ.inf' (inhabited A hn) v.floor

def count (hn : 0 < n) := v.lowest hn - 2 * up t 1 4

theorem lowest_spec (hn : 0 < n) (ht : 0 < t) :
    (t:ℝ) - 200*(t:ℝ)^(7/8:ℝ) < v.lowest hn + (1:ℝ) ∧ v.lowest hn ≤ t ∧
      A.pool.Strength (v.lowest hn) := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' (inhabited A hn) v.floor
  have hh : v.lowest hn = v.floor i := he
  refine ⟨by rw [hh]; exact (v.floor_spec ht i).1,
    by rw [hh]; exact (v.floor_spec ht i).2.1,?_⟩
  intro j
  exact (v.floor_spec ht j).2.2.mono (Nat.cast_le.mpr (Finset.inf'_le _ (mem_univ j)))

end Prices
end ThinTrees.Refined
