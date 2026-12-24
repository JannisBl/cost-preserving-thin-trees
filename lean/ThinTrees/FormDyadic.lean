module

public import ThinTrees.FormSparse
public import ThinTrees.Projection

@[expose] public section

/-! # Reducing prices to separated centers by dyadic scale -/

noncomputable section
namespace ThinTrees.Form.Prices
open Finset Tour
open scoped Classical
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P}

abbrev d (Q : Blocks P) := dist (totalTest Q) (eps T)
abbrev w (Q : Blocks P) := price (record P) (gamma t) Q
abbrev src (P : Pool T) (e : P.Edge) := G.src (P.label e)
abbrev dst (P : Pool T) (e : P.Edge) := G.dst (P.label e)
def high (Q : Blocks P) :=
  univ.filter fun e => d Q (src P e) (dst P e) < 2 * w Q e

def rad (k : ℤ) : ℝ := 2^k
def quota (t : ℕ) := 640000000 * gamma t

theorem rad_pos (k : ℤ) : 0 < rad k := by unfold rad; positivity

theorem rad_inj : Function.Injective rad :=
  (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective

theorem quota_eq (t : ℕ) : (quota t : ℝ) = 640000000 * (gamma t : ℝ) := by
  simp [quota]

theorem gamma_ge (ht : 0 < t) : 1 ≤ (gamma t : ℝ) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  exact (Real.one_le_rpow ht' (by norm_num : (0:ℝ) ≤ 1/12)).trans (Nat.le_ceil _)

theorem quota_pos (ht : 0 < t) : 0 < quota t := by
  have hh : (0:ℝ) < quota t := by rw [quota_eq]; linarith only [gamma_ge ht]
  exact_mod_cast hh

theorem metric (hQ : Test Q) (hn : 0 < n) (ht : 0 < t)
    (htri : Triangle (totalTest Q) (eps T)) : Metric (d Q) where
  nn u v := add_nonneg (dist₀_nn (test_total hQ).1 u v) (by split <;> simp [(eps_pos T hn ht).le])
  diag u := by simp [d,dist]
  symm := dist_symm _ _
  tri := dist_triangle htri

theorem low_cost (hd : Metric (d Q)) :
    ∑ e, w Q e ≤ length T (d Q) / 2 + ∑ e ∈ high Q, w Q e := by
  let f := fun e => d Q (src P e) (dst P e)
  have hp : ∑ e, f e ≤ length T (d Q) := P.subset
    (fun e => d Q (G.src e) (G.dst e)) (fun _ => hd.nn _ _)
  have hh : ∑ e, w Q e ≤ ∑ e, (f e / 2 + if e ∈ high Q then w Q e else 0) := by
    refine sum_le_sum fun e _ => ?_
    by_cases he : e ∈ high Q
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_left (div_nonneg (hd.nn _ _) (by norm_num))
    · rw [ite_eq_right he,add_zero]
      unfold f
      simp [high] at he
      linarith
  rw [sum_add_distrib,← sum_div,sum_ite_mem,univ_inter] at hh
  exact hh.trans (add_le_add_left (div_le_div_of_nonneg_right hp (by norm_num)) _)

def Bins (Q : Blocks P) (k : P.Edge → ℤ) :=
  ∀ e ∈ high Q, rad (k e) ≤ w Q e ∧ w Q e < 2 * rad (k e)

theorem bins (hd : Metric (d Q)) : ∃ k : P.Edge → ℤ, Bins Q k := by
  have hh (e : P.Edge) (he : e ∈ high Q) : ∃ k : ℤ, rad k ≤ w Q e ∧ w Q e < 2 * rad k := by
    have hw : 0 < w Q e := by linarith only [(mem_filter.mp he).2,hd.nn (src P e) (dst P e)]
    obtain ⟨k,hk,hk'⟩ := exists_mem_Ico_zpow hw (by norm_num : (1:ℝ) < 2)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm] at hk'
    exact ⟨k,hk,hk'⟩
  choose! k hk using hh
  exact ⟨k,hk⟩

def bucket (Q : Blocks P) (k : P.Edge → ℤ) (j : ℤ) :=
  (high Q).filter (fun e => k e = j)

def endpoint (Q : Blocks P) (k : P.Edge → ℤ) (j : ℤ) : Finset (Vertex n) :=
  univ.filter fun z => ∃ e ∈ bucket Q k j, z = src P e ∨ z = dst P e

variable {k : P.Edge → ℤ} {j : ℤ} {e : P.Edge}

theorem bin_price (hk : Bins Q k) (he : e ∈ bucket Q k j) :
    rad j ≤ w Q e ∧ w Q e < 2*rad j := by
  obtain ⟨heh,rfl⟩ := mem_filter.mp he
  exact hk _ heh

theorem short (hk : Bins Q k) (he : e ∈ bucket Q k j) : d Q (src P e) (dst P e) ≤ 4*rad j := by
  linarith only [(mem_filter.mp (mem_filter.mp he).1).2,(bin_price hk he).2]

theorem long (ht : 0 < t) (hn : 0 < n) (hQ : Test Q) (hk : Bins Q k)
    (he : e ∈ bucket Q k j) :
    separation (gamma t) * rad j / 10 < d Q (src P e) (dst P e) := by
  have hg : 0 < (gamma t : ℝ) := by linarith only [gamma_ge ht]
  have hp : rad j ≤ (gamma t : ℝ) * d Q (src P e) (dst P e) := by
    refine ((bin_price hk he).1.trans (price_le hQ e)).trans (mul_le_mul_of_nonneg_left ?_ hg.le)
    exact le_add_of_nonneg_right (by split <;> simp [(eps_pos T hn ht).le])
  rw [separation,div_mul_eq_mul_div,div_lt_iff₀ (by norm_num : (0:ℝ) < 10),div_lt_iff₀ (by positivity)]
  linarith only [hp,rad_pos j]

theorem far (hd : Metric (d Q)) (ht : 0 < t) (hn : 0 < n) (hQ : Test Q)
    (hk : Bins Q k) {v : Vertex n} (hv : v ∈ endpoint Q k j) :
    ∃ y, separation (gamma t) * rad j / 10 < d Q v y := by
  obtain ⟨e,he,hh⟩ := (mem_filter.mp hv).2
  rcases hh with rfl|rfl
  · exact ⟨_,long ht hn hQ hk he⟩
  · exact ⟨_,(long ht hn hQ hk he).trans_eq (hd.symm _ _)⟩

def removedCost (S : Finset (Cluster (Vertex n))) := ∑ c ∈ S, (c.points.card : ℝ) * c.r

structure Slice (Q : Blocks P) (k : P.Edge → ℤ) (j : ℤ) where
  removed : Finset (Cluster (Vertex n))
  keep : Finset (Vertex n)
  sub : keep ⊆ endpoint Q k j
  sparse : Sparse (d Q) (rad j) (quota t) keep
  good : ∀ b ∈ removed, Good (d Q) (separation (gamma t)) b
  radius : ∀ b ∈ removed, b.r = rad j
  apart : ∀ b ∈ removed, ∀ c ∈ removed, b ≠ c → ∀ v ∈ b.points, ∀ y ∈ c.points,
    separation (gamma t) * b.r < d Q v y
  bound : ∑ e ∈ bucket Q k j, w Q e ≤ 20 * (gamma t : ℝ) *
    (removedCost removed + (keep.card : ℝ) * rad j)

theorem slice (hd : Metric (d Q)) (ht : 0 < t) (hn : 0 < n) (hQ : Test Q)
    (hk : Bins Q k) (j : ℤ) : Nonempty (Slice Q k j) := by
  obtain ⟨B,hsub,hsep,hcov⟩ := maximal hd (endpoint Q k j)
    (mul_nonneg (sep_pos (gamma_ge ht)).le (rad_pos j).le)
  have hp := projection hQ ht (rad_pos j) (bucket Q k j) B
    (fun _ he => ⟨(bin_price hk he).1,short hk he⟩)
    (fun e he z hz => hcov z (mem_filter.mpr ⟨mem_univ _,e,he,hz⟩))
  obtain ⟨S,X,hs⟩ := remove (gamma_ge ht) (rad_pos j) (quota_eq t) hsep
    (fun _ hv => far hd ht hn hQ hk (hsub hv))
  refine ⟨⟨S,X,hs.sub.trans hsub,hs.sparse,fun b hb => (hs.clusters b hb).2.2,
    fun b hb => (hs.clusters b hb).1,?_,?_⟩⟩
  · intro b hb c hc hne v hv y hy
    rw [(hs.clusters b hb).1]
    exact hsep v ((hs.clusters b hb).2.1 hv) y ((hs.clusters c hc).2.1 hy)
      (fun he => disjoint_left.mp (hs.disjoint b hb c hc hne) hv (he.symm ▸ hy))
  · unfold removedCost
    rw [← hs.account]
    have hh := sum_le_sum (s := bucket Q k j) fun e he => (bin_price hk he).2.le
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right hp (rad_pos j).le])

end ThinTrees.Form.Prices
