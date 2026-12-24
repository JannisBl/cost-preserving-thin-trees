module

public import ThinTrees.FormTimeRemoval
public import ThinTrees.FormCenters

@[expose] public section

/-! # Computing the centers and the clusters of a price bin -/

namespace ThinTrees.Form.Prices.Center
open Tour Finset Optimization BinScan
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P} {j : ℤ}

def quotaQ (t : ℕ) := 640000000 * up t 1 12

theorem quotaQ_eq (t : ℕ) : quotaQ t = quota t := by rw [quotaQ,quota,(power_parameters t).1]

theorem quotaQ_pos (ht : 0 < t) : 0 < quotaQ t := (quotaQ_eq t).symm ▸ quota_pos ht

def tight (R : Data P) (j : ℤ) (x y : Vertex n) :=
  decide (distQ R x y ≤ 1 / (64 * (up t 1 12:ℚ)) * power j)

def close (R : Data P) (j : ℤ) (x y : Vertex n) := decide (distQ R x y ≤ 1000 * power j)

def points (R : Data P) (b : ℕ) (j : ℤ) : Finset (Vertex n) :=
  univ.filter fun x => ∃ e ∈ (highQ R).filter (fun e => binsQ R b e = j),
    x = src P e ∨ x = dst P e

def centers (R : Data P) (b : ℕ) (j : ℤ) := pack (tight R j) ((points R b j).sort (· ≤ ·))

def compute (R : Data P) (b : ℕ) (j : ℤ) :=
  peel (close R j) (quotaQ t) (n+1) (centers R b j)

def colors (R : Data P) (b : ℕ) (ht : 0 < t) (j : ℤ) :=
  paint (close R j) (quotaQ_pos ht) ((compute R b j).2.sort (· ≤ ·))

theorem tight_spec (h : Represents R Q b) (j : ℤ) :
    Within (tight R j) (d Q) (separation (gamma t) * rad j) := by
  intro u v
  rw [tight,decide_eq_true_eq,separation,← h.distance,← power_eq,← (power_parameters t).1]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem close_spec (h : Represents R Q b) (j : ℤ) :
    Within (close R j) (d Q) (1000*rad j) := by
  intro u v
  rw [close,decide_eq_true_eq,← h.distance,← power_eq]
  norm_cast

theorem points_eq (h : Represents R Q b) (j : ℤ) :
    points R b j = endpoint Q (binsQ R b) j := by
  simp [points,endpoint,bucket,h.high]

theorem cover (h : Represents R Q b) (ht : 0 < t) (hd : Metric (d Q)) (j : ℤ) :
    centers R b j ⊆ endpoint Q (binsQ R b) j ∧
    Separated (d Q) (separation (gamma t) * rad j) (centers R b j) ∧
    ∀ x ∈ endpoint Q (binsQ R b) j, ∃ y ∈ centers R b j,
      d Q x y ≤ separation (gamma t) * rad j := by
  have he := pack_spec hd (tight_spec h j)
    (mul_nonneg (sep_pos (gamma_ge ht)).le (rad_pos j).le) ((points R b j).sort (· ≤ ·))
  rw [Finset.sort_toFinset] at he
  simp only [Finset.mem_sort] at he
  rw [← points_eq h]
  exact he

theorem removal (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (j : ℤ) :
    Split (d Q) (gamma t) (rad j) (quota t) (centers R b j)
      (clusters (rad j) (compute R b j).1) (compute R b j).2 := by
  obtain ⟨hs,he,_⟩ := cover h ht hd j
  unfold compute
  rw [quotaQ_eq]
  exact peel_spec (close_spec h j) (gamma_ge ht) (rad_pos j) (quota_eq t) he
    (fun _ hv => far hd ht hn hQ (h.bins hd) (hs hv))
    (by simpa [Vertex] using card_le_univ (centers R b j))

theorem coloring (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (j : ℤ) :
    ∀ i, Separated (d Q) (900*rad j) ((compute R b j).2.filter fun y => colors R b ht j y = i) := by
  have hs := (removal h ht hn hd hQ j).sparse
  rw [← quotaQ_eq] at hs
  have he := paint_spec hd (close_spec h j) (rad_pos j) (quotaQ_pos ht)
    ((compute R b j).2.sort (· ≤ ·)) (sort_nodup _ _) (by rw [sort_toFinset]; exact hs)
  rw [sort_toFinset] at he
  exact he

noncomputable def slice (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (j : ℤ) : Slice Q (binsQ R b) j := by
  have hk := h.bins hd
  have hsub := (cover h ht hd j).1
  have hsep := (cover h ht hd j).2.1
  have hcov := (cover h ht hd j).2.2
  have hp := projection hQ ht (rad_pos j) (bucket Q (binsQ R b) j) (centers R b j)
    (fun _ he => ⟨(bin_price hk he).1,short hk he⟩)
    (fun e he z hz => hcov z (mem_filter.mpr ⟨mem_univ _,e,he,hz⟩))
  have hs := removal h ht hn hd hQ j
  refine ⟨_,_,hs.sub.trans hsub,hs.sparse,fun b hb => (hs.clusters b hb).2.2,
    fun b hb => (hs.clusters b hb).1,?_,?_⟩
  · intro b hb c hc hne v hv y hy
    rw [(hs.clusters b hb).1]
    exact hsep v ((hs.clusters b hb).2.1 hv) y ((hs.clusters c hc).2.1 hy)
      (fun he => disjoint_left.mp (hs.disjoint b hb c hc hne) hv (he.symm ▸ hy))
  · unfold removedCost
    rw [← hs.account]
    have hh := sum_le_sum (s := bucket Q (binsQ R b) j) fun e he => (bin_price hk he).2.le
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right hp (rad_pos j).le])

end ThinTrees.Form.Prices.Center
