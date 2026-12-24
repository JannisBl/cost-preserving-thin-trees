module

public import ThinTrees.AlgorithmicHalf
public import ThinTrees.PrizeRoutine
public import ThinTrees.GridSize

@[expose] public section

/-! # The normalized program determined by the ordered pairs

Index the active rows by a symbol and a geometric step, and the bins
by integer exponents. The two finite tables use rational comparisons.
The order is given by the first position of each endpoint in the input.
-/

namespace ThinTrees.Active
variable {m : ℕ} {O : Finset (Fin m)} {l : List (Ends m)}

def positions (hl : ListsPairs O l) : (↥O × Bool) ≃ Fin l.length where
  toFun i := ⟨l.idxOf (embed i),List.idxOf_lt_length_iff.mpr ((hl.2 _).mpr i.1.property)⟩
  invFun k := (⟨(l.get k).1,(hl.2 _).mp (l.get_mem k)⟩,(l.get k).2)
  left_inv i := by
    have h := List.idxOf_get (List.idxOf_lt_length_iff.mpr ((hl.2 (embed i)).mpr i.1.property))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun k : Ends m => k.2) h)
  right_inv k := Fin.ext (hl.1.idxOf_getElem k.val k.isLt)

theorem endpoint_length (hl : ListsPairs O l) :
    l.length = Fintype.card (↥O × Bool) := by
  simpa using (Fintype.card_congr (positions hl)).symm

def inputOrder (hl : ListsPairs O l) : Order O :=
  (positions hl).trans (Fin.castOrderIso (endpoint_length hl)).toEquiv

theorem position (hl : ListsPairs O l) (i : ↥O × Bool) :
    (inputOrder hl i).val = l.idxOf (embed i) := rfl

private theorem input_energy_range (x : Ends m → ℝ) (l : List (Ends m)) :
    pathEnergy x l = ∑ k ∈ Finset.range (l.length - 1),
      ((l.map x).getD k 0 - (l.map x).getD (k+1) 0)^2 := by
  induction l with
  | nil => simp [pathEnergy]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEnergy]
    | cons b l =>
      rw [pathEnergy, ih]
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.sum_range_succ', List.map_cons,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [add_comm]

theorem input_energy (hl : ListsPairs O l) (x : Ends m → ℝ) :
    (∑ ij ∈ path (inputOrder hl), (x (embed ij.1) - x (embed ij.2))^2) = pathEnergy x l := by
  set ord := inputOrder hl
  have hlen := endpoint_length hl
  have hidx := position hl
  rw [input_energy_range]
  refine Finset.sum_bij (fun ij _ => (ord ij.1).val) ?_ ?_ ?_ ?_
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    rw [Finset.mem_range, hlen]
    omega
  · intro a ha b hb h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact Prod.ext (ord.injective (Fin.ext h)) (ord.injective (Fin.ext (by omega)))
  · intro k hk
    rw [Finset.mem_range, hlen] at hk
    refine ⟨(ord.symm ⟨k, by omega⟩, ord.symm ⟨k+1, by omega⟩), ?_, ?_⟩ <;> simp [path]
  · intro ij hij
    have hget (i : ↥O × Bool) : (l.map x).getD (ord i).val 0 = x (embed i) := by
      rw [hidx]
      have hi := List.idxOf_lt_length_iff.mpr ((hl.2 (embed i)).mpr i.1.property)
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      exact congrArg x (List.idxOf_get hi)
    rw [(Finset.mem_filter.mp hij).2, hget, hget]

end ThinTrees.Active

namespace ThinTrees.PrizeAlgorithm.Presentation
open Midpoint Midpoint.Program Finset
variable {E : Type} [Fintype E] (w : E → ℚ) (ε : ℚ)

def scale (ε : ℚ) := 4 / ε^2
def last (ε : ℚ) := ⌈1 / (ε^2 / scale ε / 1000)⌉₊ * Nat.clog 2 ⌈2*scale ε⌉₊
def ratio (ε : ℚ) := 1+ε^2 / scale ε / 1000
def q (a : E × ℕ) := w a.1 / scale ε * (ratio ε)^a.2
def t (ε : ℚ) (j : ℤ) := ε / (4 * scale ε * (2:ℚ)^j)

def rows := (univ ×ˢ range (last ε+1)).filter fun a : E × ℕ =>
  a.2 = 0 ∨ q w ε (a.1,a.2-1) < 2*w a.1

def width := univ.sup fun e => (w e).den.size
def depth (ε : ℚ) := Nat.clog 2 ⌈4 * scale ε⌉₊
def bins := (Icc (-((width w:ℤ)+depth ε)) 1).filter fun j =>
  let l := (2:ℚ)^j
  ∃ e : E, max l (w e/(2*scale ε)) < 2*l ∧ max l (w e/(2*scale ε)) ≤ 2

noncomputable section

theorem scale_eq : (scale ε:ℝ) = 4/(ε:ℝ)^2 := by simp [scale]
theorem last_eq : last ε = rowLimit (scale ε) ε := by
  have h (q : ℚ) : ⌈q⌉₊ = ⌈(q:ℝ)⌉₊ := by
    apply eq_of_forall_ge_iff
    intro n
    rw [Nat.ceil_le,Nat.ceil_le]
    norm_cast
  rw [last,rowLimit,h,h (2*scale ε)]
  push_cast
  rfl

omit [Fintype E] in
theorem q_eq (a : E × ℕ) :
    (q w ε a : ℝ) = geometric (w a.1) (scale ε) ε a.2 := by
  simp [q,geometric,ratio]

theorem t_eq (j : ℤ) :
    (t ε j : ℝ) = (ε:ℝ) / (4 * (scale ε:ℝ) * (2:ℝ)^j) := by
  simp [t]

variable {w ε} (hw : ∀ e, 0 < (w e:ℝ)) (he : (0:ℝ) < ε)

include hw he in
theorem mem_rows (a : E × ℕ) :
    a ∈ rows w ε ↔ inGrid (w a.1) (scale ε) ε a.2 := by
  have ha : (0:ℝ) < scale ε := by rw [scale_eq]; positivity
  have hq : q w ε (a.1,a.2-1) < 2*w a.1 ↔
      geometric (w a.1) (scale ε) ε (a.2-1) < 2*(w a.1:ℝ) := by
    rw [← Rat.cast_lt (K := ℝ),q_eq]
    simp
  simp only [rows,mem_filter,mem_product,mem_univ,true_and,mem_range,hq,last_eq]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  apply Nat.lt_succ_of_le
  rcases h with h|h
  · omega
  by_contra! h₀
  have hd : 1 ≤ 1 + (ε:ℝ)^2/(scale ε)/1000 := le_add_of_nonneg_right (by positivity)
  have hr := (rowLimit_spec ha he).trans (pow_le_pow_right₀ hd
    (show rowLimit (scale ε) ε ≤ a.2-1 by omega))
  exact h.not_ge ((show 2*(w a.1:ℝ) = (w a.1:ℝ)/(scale ε)*(2*(scale ε:ℝ)) by
    field_simp).le.trans (mul_le_mul_of_nonneg_left hr (div_nonneg (hw _).le ha.le)))

include hw he in
theorem mem_bins (j : ℤ) :
    j ∈ bins w ε ↔ inBins (fun e => w e) (scale ε) ((2:ℝ)^j) := by
  have ha : (0:ℝ) < scale ε := by rw [scale_eq]; positivity
  have hp (e) : 1 ≤ (w e:ℝ) * 2^(width w) := by
    apply denominator_prize (by exact_mod_cast hw e)
    exact (Nat.size_le.mp (le_sup (f := fun e => (w e).den.size) (mem_univ e))).le
  have hd : 4*(scale ε:ℝ) ≤ 2^depth ε := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) ⌈4*scale ε⌉₊
    exact_mod_cast (Nat.le_ceil _).trans (Nat.cast_le.mpr h : (⌈4*scale ε⌉₊:ℚ) ≤ ↑(2^depth ε : ℕ))
  rw [bins,mem_filter,mem_Icc]
  constructor
  · rintro ⟨_,e,h₁,h₂⟩
    let x := max ((2:ℚ)^j) (w e/(2*scale ε))
    refine ⟨by positivity,⟨j,rfl⟩,e,x,?_,?_,?_,?_⟩
    · simp [x]
    · simpa using (Rat.cast_lt (K := ℝ)).mpr (show x < 2*(2:ℚ)^j from h₁)
    · simp [x]
    · exact_mod_cast (show x ≤ 2 from h₂)
  rintro ⟨_,_,e,u,h₁,h₂,h₃,h₄⟩
  have hm := max_le h₁ h₃
  refine ⟨⟨?_,?_⟩,e,?_,?_⟩
  · apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [zpow_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast,
      inv_le_iff_one_le_mul₀ (by positivity)]
    have hh := (div_le_iff₀ (by positivity : 0 < 2*(scale ε:ℝ))).mp h₃
    have h' : (w e:ℝ) ≤ (2:ℝ)^depth ε * 2^j := by nlinarith
    linarith only [hp e,mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (2:ℝ)^width w)]
  · exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (by rw [zpow_one]; exact h₁.trans h₄)
  · apply (Rat.cast_lt (K := ℝ)).mp; simpa using hm.trans_lt h₂
  · apply (Rat.cast_le (K := ℝ)).mp; simpa using hm.trans h₄

end
end ThinTrees.PrizeAlgorithm.Presentation
