module

public import ThinTrees.OptTimeLog
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

/-! # Binary rational logarithm approximation

The exponent search starts at minus the input bit length. Count the
successive powers of two below the argument, including equality. For
the precision search use a strict comparison, so exact powers of two
give the correct ceiling logarithm. Both searches operate on unary
indices while every rational quantity stays in binary.
-/

namespace ThinTrees.RuntimeEntropy
open Turing.MultiTapeTM ComputableInPolyTime Optimization

namespace Log

def width (q : ℚ) := (encRat q).length

def shift (q : ℚ) :=
  ((List.range (2*width q)).filter fun i =>
    decide ((2:ℚ)^(i+1) / 2^width q ≤ q)).length

def exponent (q : ℚ) := (shift q : ℚ) - (width q : ℚ)

def scale (q : ℚ) := (2:ℚ)^shift q / 2^width q

def precision (q h : ℚ) :=
  ((List.range (maxTerms (width q) (width h))).filter fun i =>
    decide ((2:ℚ)^i < 64 * (|exponent q| + 1) / h)).length

theorem width_time : ComputableInPolyTime width encRat encUnary := encoding_length encRat

theorem shift_time : ComputableInPolyTime shift encRat encUnary := by
  have hq := fst encRat encUnary
  have hi := snd encRat encUnary
  unfold shift
  apply length_list'
  apply filterWithInput (unary_range' (unary_mul' (const 2) width_time))
  exact rat_le' (rat_div' (rat_pow' (const 2) (unary_succ.comp hi))
    (rat_pow' (const 2) (width_time.comp hq))) hq

theorem exponent_time : ComputableInPolyTime exponent encRat encRat :=
  rat_sub' (rat_natCast.comp (unary_to_binary.comp shift_time))
    (rat_natCast.comp (unary_to_binary.comp width_time))

theorem scale_time : ComputableInPolyTime scale encRat encRat :=
  rat_div' (rat_pow' (const 2) shift_time) (rat_pow' (const 2) width_time)

theorem abs_time : ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat := by
  have he : (fun q : ℚ => |q|) = fun q => if 0 ≤ q then q else -q := by
    funext q
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (lt_of_not_ge ‹_›)
  rw [he]
  exact ite_decide (rat_le' (const 0) id') id' (rat_neg' id')

theorem precision_time : ComputableInPolyTime (fun p : ℚ × ℚ => precision p.1 p.2)
    (encProd encRat encRat) encUnary := by
  have hq := fst encRat encRat
  have hh := snd encRat encRat
  have hN := unary_add' (unary_add' (const 6) (width_time.comp hq)) (width_time.comp hh)
  have ht := rat_div' (rat_mul' (const 64)
    (rat_add' (abs_time.comp (exponent_time.comp hq)) (const 1))) hh
  unfold precision maxTerms
  apply length_list'
  apply filterWithInput (unary_range' hN)
  exact rat_lt' (rat_pow' (const 2) (snd _ encUnary)) (ht.comp (fst _ encUnary))

theorem series_time : ComputableInPolyTime (fun p : ℚ × ℕ => series p.1 p.2)
    (encProd encRat encUnary) encRat := by
  have hy := (fst (encProd encRat encUnary) encUnary).fst'
  have hj := snd (encProd encRat encUnary) encUnary
  have ho := unary_succ.comp (unary_mul' (const 2) hj)
  have hr := rat_div' (rat_sub' hy (const 1)) (rat_add' hy (const 1))
  have hd := rat_add' (rat_mul' (const 2) (rat_natCast.comp (unary_to_binary.comp hj))) (const 1)
  have hsum : ∀ (n : ℕ) (f : ℕ → ℚ),
      ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
    intro n f
    have he : Finset.range n = (List.range n).toFinset := by ext; simp
    rw [he,List.sum_toFinset _ List.nodup_range]
  simp only [series,hsum]
  apply rat_mul' (const 2)
  apply rat_sum.comp
  apply listTabulate (snd encRat encUnary)
  exact rat_div' (rat_pow' hr ho) hd

lemma width_spec (q : ℚ) : Bits (width q) q := by
  unfold Bits width
  rw [length_encRat]
  constructor <;> exact (Nat.size_le.mp (by omega)).le

private lemma count_lt (N t : ℕ) (f : ℕ → Bool) (h : t ≤ N)
    (hf : ∀ i, f i = true ↔ i < t) : ((List.range N).filter f).length = t := by
  have he : ((List.range N).filter f).toFinset = Finset.range t := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,hf,Finset.mem_range]
    omega
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),he,Finset.card_range]

variable {q h : ℚ}

theorem shift_eq (hq : 0 < q) : (shift q : ℤ) - (width q : ℤ) = Int.log 2 q := by
  have hl := log_abs_le hq (width_spec q)
  let t := (Int.log 2 q + width q).toNat
  suffices he : shift q = t by unfold t at he; omega
  unfold shift
  apply count_lt _ t _ (by unfold t; omega)
  intro i
  rw [decide_eq_true_eq]
  have hlog := Int.zpow_le_iff_le_log (x := (↑(i+1:ℕ) : ℤ) - ↑(width q))
    (by decide : 1 < 2) hq
  rw [zpow_sub₀ (by norm_num),zpow_natCast,zpow_natCast] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  rw [hlog]
  unfold t
  omega

theorem exponent_eq (hq : 0 < q) : exponent q = (Int.log 2 q : ℚ) := by
  unfold exponent
  exact_mod_cast shift_eq hq

theorem scale_eq (hq : 0 < q) : scale q = (2:ℚ)^Int.log 2 q := by
  rw [← shift_eq hq,zpow_sub₀ (by norm_num),zpow_natCast,zpow_natCast]
  rfl

theorem precision_eq (hq : 0 < q) (hh : 0 < h) : precision q h = terms (Int.log 2 q) h := by
  unfold precision
  apply count_lt _ _ _ (terms_le (log_abs_le hq (width_spec q)) hh (width_spec h))
  intro i
  rw [decide_eq_true_eq,exponent_eq hq,terms,← not_le,← not_le (a := _ ) (b := i),
    Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  push_cast
  rfl

end Log

def logApprox (q h : ℚ) : ℚ :=
  let N := Log.precision q h
  Log.exponent q * series 2 N + series (q / Log.scale q) N

theorem logApprox_eq {q h : ℚ} (hq : 0 < q) (hh : 0 < h) :
    logApprox q h = Optimization.approxLog q h := by
  simp only [logApprox,Log.precision_eq hq hh,Log.exponent_eq hq,Log.scale_eq hq,approxLog]

theorem logApprox_time : ComputableInPolyTime (fun p : ℚ × ℚ => logApprox p.1 p.2)
    (encProd encRat encRat) encRat := by
  have hq := fst encRat encRat
  have hy := rat_div' hq (Log.scale_time.comp hq)
  have h₁ := Log.series_time.comp ((const (encIn := encProd encRat encRat)
    (encOut := encRat) (2 : ℚ)).prod Log.precision_time)
  have h₂ := Log.series_time.comp (hy.prod Log.precision_time)
  simpa only [Function.comp_def,logApprox] using
    rat_add' (rat_mul' (Log.exponent_time.comp hq) h₁) h₂

end ThinTrees.RuntimeEntropy
