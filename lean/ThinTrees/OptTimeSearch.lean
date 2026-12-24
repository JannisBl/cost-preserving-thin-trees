module

public import ThinTrees.OptTimeLog
public import ThinTrees.TimePoly

@[expose] public section

/-! # Bounded power comparisons for the entropy oracle

These scans count successful comparisons against powers in a finite
interval. They implement the two logarithmic integer parameters without
requiring any real-number computation.
-/

namespace ThinTrees.Optimization
open Finset

def readExponent (b : ℕ) (q : ℚ) : ℤ :=
  ((range (2*b)).filter (fun i : ℕ => (2:ℚ)^((i:ℤ)+1-b) ≤ q)).card - (b:ℤ)

def readTerms (N : ℕ) (k : ℤ) (h : ℚ) : ℕ :=
  ((range N).filter (fun i => (2:ℚ)^i < 64 * (|(k:ℚ)|+1) / h)).card

variable {b c : ℕ} {q h : ℚ}

theorem readExponent_correct (hq : 0 < q) (hb : Bits b q) :
    readExponent b q = Int.log 2 q := by
  let k := Int.log 2 q
  have hk : k.natAbs ≤ b := log_abs_le hq hb
  have hiff (i : ℤ) : (2:ℚ)^i ≤ q ↔ i ≤ k := by
    constructor
    · intro hi
      have hr : q < (2:ℚ)^(k+1) := by simpa [k] using Int.lt_zpow_succ_log_self (by decide : 1 < 2) q
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp (hi.trans_lt hr)
      omega
    · intro hi
      apply (zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hi).trans
      simpa [k] using Int.zpow_log_le_self (by decide : 1 < 2) hq
  have he : (range (2*b)).filter (fun i : ℕ => (2:ℚ)^((i:ℤ)+1-b) ≤ q) =
      range (k+b).toNat := by
    ext i
    rw [mem_filter,mem_range,mem_range,hiff]
    omega
  rw [readExponent,he,card_range]
  unfold k at *
  omega

theorem readTerms_correct {k : ℤ} (hk : k.natAbs ≤ b) (hh : 0 < h) (hc : Bits c h) :
    readTerms (maxTerms b c) k h = terms k h := by
  have hn := terms_le hk hh hc
  have hiff (i : ℕ) : (2:ℚ)^i < 64 * (|(k:ℚ)|+1) / h ↔ i < terms k h := by
    rw [← not_le,← not_le,terms,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
    push_cast
    rfl
  have he : (range (maxTerms b c)).filter (fun i => (2:ℚ)^i < 64 * (|(k:ℚ)|+1) / h) =
      range (terms k h) := by
    ext i
    rw [mem_filter,mem_range,mem_range,hiff]
    omega
  rw [readTerms,he,card_range]

def boundedLog (b c : ℕ) (q h : ℚ) : ℚ :=
  let k := readExponent b q
  let n := readTerms (maxTerms b c) k h
  k * series 2 n + series (q / 2^k) n

theorem boundedLog_eq (hq : 0 < q) (hb : Bits b q) (hh : 0 < h) (hc : Bits c h) :
    boundedLog b c q h = approxLog q h := by
  simp only [boundedLog, readExponent_correct hq hb, readTerms_correct (log_abs_le hq hb) hh hc]
  rfl

def probeWork (b c : ℕ) := 5 + maxTerms b c * 4 + (65 + (b+2) + 1 + (c+1) + 1)

/-- Both comparison operands are evaluated by bounded rational operations.
The first range contains 2b indices and the second contains 6 + b + c. -/
theorem probes_work {I : ℚ → Prop} (hq : 0 < q) (hb : Bits b q) (hc : Bits c h)
    (hi : I q) (hj : I h) :
    let w := probeWork b c
    let k := readExponent b q
    (∀ i ∈ range (2*b), Work I w ((2:ℚ)^((i:ℤ)+1-b)) ∧ Work I w q) ∧
    (∀ i ∈ range (maxTerms b c), Work I w ((2:ℚ)^i) ∧ Work I w (64*(|(k:ℚ)|+1)/h)) := by
  intro w k
  have hk : k.natAbs ≤ b := by rw [show k = _ from readExponent_correct hq hb]; exact log_abs_le hq hb
  unfold w probeWork maxTerms
  constructor
  · intro i hi'
    have := mem_range.mp hi'
    exact ⟨(Work.zpow_two (b := b) (by omega)).mono (by omega), (Work.read hi hb).mono (by omega)⟩
  · intro i hi'
    have := mem_range.mp hi'
    have h64 : Work I 65 64 := by simpa using Work.nat (I := I) 64
    have hx : Work I (b+2) (|(k:ℚ)|+1) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      simpa using (Work.nat (I := I) (k.natAbs+1)).mono (b := b+2) (by omega)
    exact ⟨(Work.two.pow i).mono (by omega),
      ((h64.mul hx).div (Work.read hj hc)).mono (by omega)⟩

/-- Sum the costs of the two operands and one comparison for every probe.
The series cost is charged separately. -/
def searchWork (b c : ℕ) := (2*b + maxTerms b c) * (2 * probeWork b c + 1)

theorem search_poly {m w : ℕ → ℕ} (hm : Time.Poly m) (hw : Time.Poly w) :
    Time.Poly (fun n => searchWork (m n) (w n)) := by
  let N := ((Time.Poly.const 6).add hm).add hw
  let y := ((((Time.Poly.const 65).add (hm.add (.const 2))).add (.const 1)).add
    (hw.add (.const 1))).add (.const 1)
  let p := ((Time.Poly.const 5).add (N.mul (.const 4))).add y
  exact (((Time.Poly.const 2).mul hm).add N).mul (((Time.Poly.const 2).mul p).add (.const 1))

end ThinTrees.Optimization
