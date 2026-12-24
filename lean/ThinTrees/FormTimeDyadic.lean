module

public import ThinTrees.FormTimePrices

@[expose] public section

/-! # A bounded search for the dyadic price bin

The algorithm scans an integer interval using rational powers of two.
Every positive input of height b is between 2^(-b) and 2^b, so no
unbounded search or real logarithm is needed.
-/

namespace ThinTrees.Form.Prices
open Finset Optimization

namespace BinScan
variable {b : ℕ} {y : ℚ} {j : ℤ}

def indices (b : ℕ) := Icc (-(b:ℤ)) (b:ℤ)
def power (j : ℤ) : ℚ := 2^j

theorem power_eq (j : ℤ) : (power j:ℝ) = rad j := by simp [power,rad]

theorem power_pos (j : ℤ) : 0 < power j := by unfold power; positivity

theorem power_step (j : ℤ) : power (j+1) = 2 * power j := by
  rw [power,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_one,mul_comm,power]

theorem power_mono : StrictMono power := zpow_right_strictMono₀ (by norm_num : (1:ℚ)<2)

theorem index_count (b : ℕ) : (indices b).card = 2*b+1 := by
  rw [indices,Int.card_Icc]; omega

theorem index_abs (h : j ∈ indices b) : j.natAbs ≤ b := by
  rw [indices,mem_Icc] at h; omega

theorem power_work {I : ℚ → Prop} (h : j ∈ indices b) :
    Work I (5+4*b) (power j) := by
  have ha := index_abs h
  cases j with
  | ofNat j =>
    simp only [Int.ofNat_eq_natCast,Int.natAbs_natCast] at ha
    simp only [power,Int.ofNat_eq_natCast,zpow_natCast]
    exact (Work.two.pow j).mono (by omega)
  | negSucc j =>
    rw [power,show Int.negSucc j = -((j+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,← one_div]
    exact (Work.one.div (Work.two.pow _)).mono (by omega)

theorem range (hy : Bits b y) (hp : 0 < y) :
    power (-(b:ℤ)) ≤ y ∧ y ≤ power (b:ℤ) := by
  have hi := hy.inv.abs_le
  rw [abs_of_pos (inv_pos.mpr hp)] at hi
  rw [power,power,zpow_neg,zpow_natCast]
  exact ⟨(inv_le_comm₀ (by positivity) hp).mpr hi,(le_abs_self y).trans hy.abs_le⟩

def eligible (b : ℕ) (y : ℚ) := (indices b).filter fun j => power j ≤ y

def scan (b : ℕ) (y : ℚ) :=
  if h : (eligible b y).Nonempty then (eligible b y).max' h else 0

theorem scan_index (b : ℕ) (y : ℚ) : scan b y ∈ indices b := by
  unfold scan
  split
  · rename_i h
    exact (mem_filter.mp (max'_mem _ h)).1
  simp [indices]

theorem scan_spec (hy : Bits b y) (hp : 0 < y) :
    power (scan b y) ≤ y ∧ y < 2*power (scan b y) := by
  obtain ⟨hl,hu⟩ := range hy hp
  have hn : (eligible b y).Nonempty := ⟨-(b:ℤ),mem_filter.mpr ⟨by simp [indices],hl⟩⟩
  rw [scan,dite_eq_left hn,← power_step]
  refine ⟨(mem_filter.mp (max'_mem _ hn)).2,?_⟩
  by_contra! he
  have hle := power_mono.le_iff_le.mp (he.trans hu)
  have hm := (mem_Icc.mp (mem_filter.mp (max'_mem _ hn)).1).1
  have hh := le_max' _ _ (show (eligible b y).max' hn + 1 ∈ eligible b y from
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,he⟩)
  omega

end BinScan

open BinScan
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P}

def binsQ (R : Data P) (b : ℕ) (e : P.Edge) := scan (priceCost n t b) (priceQ R e)

def highQ (R : Data P) : Finset P.Edge :=
  univ.filter fun e => distQ R (src P e) (dst P e) < 2 * priceQ R e

theorem Represents.high (h : Represents R Q b) : highQ R = high Q := by
  ext e
  simp only [highQ,Prices.high,mem_filter,mem_univ,true_and]
  rw [← h.distance,← h.price]
  norm_cast

theorem Represents.bins (h : Represents R Q b) (hd : Tour.Metric (d Q)) : Bins Q (binsQ R b) := by
  intro e he
  have hh : 0 < w Q e := by linarith only [(mem_filter.mp he).2,hd.nn (src P e) (dst P e)]
  rw [← h.price] at hh ⊢
  rw [← power_eq]
  exact_mod_cast scan_spec (h.price_work e).bits (by exact_mod_cast hh)

theorem Represents.index (R : Data P) (e : P.Edge) :
    binsQ R b e ∈ indices (priceCost n t b) := scan_index _ _

end ThinTrees.Form.Prices
