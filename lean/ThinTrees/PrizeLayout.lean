module

public import ThinTrees.PrizeScales

@[expose] public section
/-! # The actual grid, bin and coordinate counts in Lemma 3.6 -/

namespace ThinTrees.PrizeAlgorithm
open Midpoint Optimization Marginal Finset
open Midpoint.Program

def prizeWidth (b : ℕ) := b + 1 + (1+b*(b+1+1)) + 1
def rowBound (b : ℕ) := (4000*b^4)*(8*b^2)
def scaleBound (b : ℕ) := prizeWidth b + 16*b^2 + 2
def gridBound (b : ℕ) := b * (rowBound b + 1)

def coords (e g k : ℕ) :=
  (2*e)^2 + e + g*(2 + (2*e)^2 + e) + k*((2*e)^2 + e)
def dimension (b : ℕ) := coords b (gridBound b) (scaleBound b)

theorem layout_poly : Time.Poly dimension := by
  unfold dimension coords gridBound rowBound scaleBound prizeWidth
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.pow |
    apply Time.Poly.add | apply Time.Poly.mul

variable {m b Λ : ℕ} {p : QVector m} {O : Label m} {ε : ℚ}

def source (p : QVector m) (ε : ℚ) (x : ℚ) := x = ε ∨ ∃ i, x = p i

structure LevelSize (p : QVector m) (ε : ℚ) (Λ b : ℕ) : Prop where
  edges : m ≤ b
  prizes : Marginal.bits p ≤ b
  eps : Bits b ε
  inverse : ⌈ε⁻¹⌉₊ ≤ b
  guess : Λ.size ≤ b

/-- For a single call of the halving lemma, the guess need not come
from doubling. Only its binary length appears in this parameter. -/
def levelInput (p : QVector m) (ε : ℚ) (Λ : ℕ) :=
  m + Marginal.bits p + ε.num.natAbs.size + ε.den.size + ⌈ε⁻¹⌉₊ + Λ.size

theorem level_size (p : QVector m) (ε : ℚ) (Λ : ℕ) :
    LevelSize p ε Λ (levelInput p ε Λ) := by
  unfold levelInput
  refine ⟨by omega,by omega,⟨?_,?_⟩,by omega,by omega⟩ <;>
    exact (Nat.size_le.mp (by omega)).le

theorem LevelSize.normalized (s : LevelSize p ε Λ b) (O : Label m) (e : Fin m) :
    Work (source p ε) (prizeWidth b) (p e / ∑ i ∈ O, p i) := by
  have h (i : Fin m) : Work (source p ε) (b+1) (p i) :=
    .read (.inr ⟨i,rfl⟩) ((coord_bits p i).mono s.prizes)
  have hm := (show O.card ≤ m by simpa using card_le_univ O).trans s.edges
  exact ((h e).div (Work.sum O p (fun i _ => h i))).mono
    (by unfold prizeWidth; gcongr)

theorem scale_estimate {a : ℝ} (ha : 0 < a) (hi : a⁻¹ ≤ b) :
    rowLimit (4/a^2) a ≤ rowBound b ∧ 4 * (4/a^2) ≤ (2:ℝ)^(16*b^2) := by
  have hh : 4/a^2 = 4*(a⁻¹)^2 := by rw [inv_pow, div_eq_mul_inv]
  have h : 1 / (a^2/(4/a^2)/1000) = 4000*(a⁻¹)^4 := by field_simp; ring
  constructor
  · unfold rowLimit rowBound
    apply Nat.mul_le_mul
    · apply Nat.ceil_le.mpr
      rw [h]; push_cast; gcongr
    · apply Nat.clog_le_of_le_pow
      apply le_trans _ Nat.lt_two_pow_self.le
      apply Nat.ceil_le.mpr
      rw [hh, ← mul_assoc]
      push_cast
      norm_num
      rw [← inv_pow]
      gcongr
  rw [hh, ← mul_assoc]
  have ht : ((16*b^2:ℕ):ℝ) ≤ (2:ℝ)^(16*b^2) := by exact_mod_cast Nat.lt_two_pow_self.le
  apply le_trans _ ht
  push_cast
  norm_num
  rw [← inv_pow]
  gcongr

/-- Bound both candidate tables before applying the membership filters.
In particular scanning the exponents never iterates over a denominator. -/
theorem LevelSize.candidates (s : LevelSize p ε Λ b) (O : Label m) (he : (0:ℝ) < ε) :
    let w := fun e : ↥O => p e.val / ∑ i ∈ O, p i
    ((univ : Finset ↥O) ×ˢ range (Presentation.last ε+1)).card ≤ gridBound b ∧
    (Icc (-((Presentation.width w:ℤ)+Presentation.depth ε)) 1).card ≤ scaleBound b + 1 := by
  intro w
  have hi : (ε:ℝ)⁻¹ ≤ b := by exact_mod_cast Nat.ceil_le.mp s.inverse
  obtain ⟨hr,hd⟩ := scale_estimate he hi
  constructor
  · rw [card_product,card_univ,Fintype.card_coe,card_range,
      Presentation.last_eq,Presentation.scale_eq]
    exact Nat.mul_le_mul
      ((show O.card ≤ m by simpa using card_le_univ O).trans s.edges) (Nat.succ_le_succ hr)
  have hw : Presentation.width w ≤ prizeWidth b + 1 := by
    apply Finset.sup_le
    intro e _
    apply Nat.size_le.mpr
    rw [pow_succ]
    have h := (s.normalized O e.val).bits.2
    change (w e).den ≤ 2^prizeWidth b at h
    have h₀ := (w e).den_pos
    omega
  have hD : Presentation.depth ε ≤ 16*b^2 := by
    apply Nat.clog_le_of_le_pow
    apply Nat.ceil_le.mpr
    rw [← Presentation.scale_eq] at hd
    exact_mod_cast hd
  rw [Int.card_Icc,scaleBound]
  omega

theorem grid_index {w a u : ℝ} {j : ℕ} (hw : 0 < w) (ha : 0 < a) (hu : 0 < u)
    (h : inGrid w a u j) : j ≤ rowLimit a u := by
  rcases h with rfl | h
  · omega
  by_contra! hh
  have hd : 1 ≤ 1 + u^2/a/1000 := le_add_of_nonneg_right (by positivity)
  have hr := (rowLimit_spec ha hu).trans (pow_le_pow_right₀ hd (show rowLimit a u ≤ j-1 by omega))
  exact h.not_ge ((show 2*w = w/a*(2*a) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left hr (by positivity)))

theorem scale_index {E : Type} {w : E → ℝ} {a : ℝ} {j : ℤ} {l d : ℕ}
    (ha : 0 < a) (hw : ∀ e, 1 ≤ w e * 2^l) (hd : 4*a ≤ 2^d)
    (h : inBins w a ((2:ℝ)^j)) : j.natAbs ≤ l+d+2 := by
  obtain ⟨_,_,e,u,h₁,h₂,h₃,h₄⟩ := h
  have hu : j ≤ 1 := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (by rw [zpow_one]; exact h₁.trans h₄)
  have hl : -((l:ℤ)+d) ≤ j := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [zpow_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast,
      inv_le_iff_one_le_mul₀ (by positivity)]
    have hh := (div_le_iff₀ (by positivity : 0 < 2*a)).mp h₃
    have h' : w e ≤ (2:ℝ)^d * 2^j := by nlinarith
    linarith only [hw e,mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (2:ℝ)^l)]
  omega

variable {G D : Type} [Fintype G] [Fintype D] {P : Program (↥O × Bool) ↥O G D}
  {ord : Active.Order O}

structure Layout (P : Program (↥O × Bool) ↥O G D) (b : ℕ) : Prop where
  symbols : Fintype.card ↥O ≤ b
  grid : Fintype.card G ≤ gridBound b
  bins : Fintype.card D ≤ scaleBound b
  rows : ∀ g, ∃ i ≤ rowBound b, P.q g = geometric (P.p (P.edge g)) P.A P.ε i
  scales : ∀ j, ∃ k : ℤ, k.natAbs ≤ scaleBound b ∧ P.t j = P.ε / (4*P.A*(2:ℝ)^k)

theorem Layout.coordinates (h : Layout P b) :
    coords (Fintype.card ↥O) (Fintype.card G) (Fintype.card D) ≤ dimension b := by
  have := h.symbols
  have := h.grid
  have := h.bins
  unfold dimension coords
  gcongr

private theorem card_set {α β : Type} [Fintype α] {S : Set β} (e : α ≃ ↥S) :
    Fintype.card α = S.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  rfl

theorem LevelSize.layout (s : LevelSize p ε Λ b) (h : P.RootSetup ord) (hex : P.ExactRows)
    (he : (ε:ℝ) = P.ε)
    (hp : ∀ e : ↥O, P.p e = (p e.val:ℝ) / cost (real p) (incidence O)) :
    Layout P b := by
  have hm : Fintype.card ↥O ≤ b :=
    (by simpa using (show O.card ≤ m by simpa using card_le_univ O).trans s.edges)
  have hlow (e) : 1 ≤ P.p e * 2^(prizeWidth b) := by
    have hq : ((p e.val / ∑ i ∈ O, p i : ℚ) : ℝ) = P.p e := by
      rw [hp,cost_incidence]; simp [real]
    rw [← hq]
    exact denominator_prize (by exact_mod_cast (show (0:ℝ) < ↑(p e.val / ∑ i ∈ O, p i : ℚ)
      by rw [hq]; exact h.prizes e)) (s.normalized O e.val).bits.2
  have hlim : P.ε⁻¹ ≤ b := by rw [← he]; exact_mod_cast Nat.ceil_le.mp s.inverse
  have ha := P.A_pos
  obtain ⟨hrow,hd⟩ := scale_estimate P.eps_pos hlim
  obtain ⟨rows,bins,hr,hb⟩ := hex
  refine ⟨hm,?_,?_,?_,?_⟩
  · rw [card_set rows]
    exact (grid_size h.prizes ha P.eps_pos).trans
      (Nat.mul_le_mul hm (Nat.add_le_add_right hrow 1))
  · rw [card_set bins]
    exact bin_size ha hlow hd
  · intro g
    have hi : inGrid (P.p (rows g).val.1) P.A P.ε (rows g).val.2 := (rows g).property
    exact ⟨_,(grid_index (h.prizes _) ha P.eps_pos hi).trans hrow,(hr g).2⟩
  · intro j
    have hbin : inBins P.p P.A (bins j).val := (bins j).property
    obtain ⟨k,hk⟩ := hbin.2.1
    rw [hk] at hbin
    exact ⟨k,scale_index ha hlow hd hbin,by rw [hb,hk]⟩

end ThinTrees.PrizeAlgorithm
