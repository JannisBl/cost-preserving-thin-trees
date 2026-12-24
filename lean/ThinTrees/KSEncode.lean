module

public import ThinTrees.KSEncodeData
public import ThinTrees.RuntimeSigning
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

/-! # Encoding signing queries for the OpenAI stack machine

The dimensions and rational entries must use the bit format of
`OAI.CurrentKS.Input.encode`. Negative integers carry the predecessor of
their magnitude. Natural numbers are little endian with escaped bits.
-/

namespace ThinTrees.Discrepancy.KS
open OAI.CurrentKS Turing.MultiTapeTM ComputableInPolyTime

private theorem digits_pos (n : PosNum) : Computability.encodePosNum n = (n : ℕ).bits := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    rw [Computability.encodePosNum, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits, ih]
    exact ne_of_gt (PosNum.to_nat_pos n)
  | bit1 n ih =>
    rw [Computability.encodePosNum, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits, ih]

private theorem digits (n : ℕ) : Computability.encodeNat n = encNat n := by
  unfold Computability.encodeNat
  rw [encNat_apply]
  conv_rhs => rw [← Num.to_of_nat n]
  cases (n : Num) with
  | zero => rfl
  | pos m => exact digits_pos m

private theorem frame_eq (w : List Bool) :
    frame w = w.flatMap (fun b => [false, b]) ++ [true] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frame, ih]

private theorem nat_time : ComputableInPolyTime encodeNat encNat encBits := by
  have hd : ComputableInPolyTime Computability.encodeNat encNat encBits :=
    of_eq fun n => digits n
  have hf := flatMapToBitsWithInput (f := fun _ b => [false, b]) (bitsToList.comp hd)
    (bitsCons (const false) (bitsCons (snd _ _) (const [])))
  exact (bitsAppend hf (const [true])).of_enc_eq fun n => by
    simp only [encodeNat, frame_eq, Function.comp_apply]

private theorem int_time : ComputableInPolyTime encodeInt encIntBin encBits := by
  have hmag := intBin_isNeg.ite (binary_sub' intBin_natAbs (const 1)) intBin_natAbs
  refine (bitsCons intBin_isNeg (nat_time.comp hmag)).of_enc_eq fun z => ?_
  cases z with
  | ofNat n => simp [encodeInt, not_lt.mpr (Int.natCast_nonneg n)]
  | negSucc n => simp [encodeInt]

private def encodeEntry (q : ℚ) : List Bool := encodeComplex (entry q, entry 0)

private theorem entry_time : ComputableInPolyTime encodeEntry encRat encBits :=
  bitsAppend (bitsAppend (int_time.comp rat_num) (nat_time.comp rat_den)) (const (entry 0).encode)

/-- Each matrix has its own initial delimiter, including an empty matrix. -/
def encodeMatrix (M : List (List ℚ)) : List Bool :=
  true :: (M.map (fun row => row.flatMap encodeEntry)).flatten

private theorem matrix_time :
    ComputableInPolyTime encodeMatrix (encList (encList encRat)) encBits := by
  have hrow : ComputableInPolyTime (fun row => row.flatMap encodeEntry) (encList encRat) encBits :=
    flatMapToBitsWithInput (f := fun _ => encodeEntry) id' (entry_time.comp (snd _ _))
  exact bitsCons (const true) (bitsFlatten (map hrow))

/-- The shape of the first matrix determines the order of a nonempty
family. The caller may return an empty answer directly for an empty family. -/
def encode (H : SigningData.Input) : List Bool :=
  encodeNat (H.headD []).length ++ encodeNat H.length ++ (H.map encodeMatrix).flatten

theorem encode_time : ComputableInPolyTime encode SigningData.encInput encBits := by
  have hdim : ComputableInPolyTime (fun H : SigningData.Input => (H.headD []).length)
      SigningData.encInput encNat :=
    length_list_binary' (listHeadDWithInput id' (const []))
  exact bitsAppend (bitsAppend (nat_time.comp hdim) (nat_time.comp (length_list_binary _)))
    (bitsFlatten (map matrix_time))

private theorem row_spec {d : ℕ} (q : Fin d → ℚ) :
    (List.ofFn q).flatMap encodeEntry =
      (List.ofFn (fun i => (entry (q i), entry 0))).flatMap encodeComplex := by
  have h : List.ofFn (fun i => (entry (q i), entry 0)) =
      (List.ofFn q).map (fun a => (entry a, entry 0)) := by rw [List.map_ofFn]; rfl
  rw [h, List.flatMap_map]
  rfl

theorem encode_spec {s d : ℕ} (H : Fin s → Matrix (Fin d) (Fin d) ℚ) (hs : 0 < s) :
    encode (SigningData.matrices H) = (input H).encode := by
  have hd : ((SigningData.matrices H).headD []).length = d := by
    cases s with
    | zero => omega
    | succ s => simp [SigningData.matrices, List.ofFn_succ]
  rw [encode, hd]
  simp only [SigningData.matrices, List.length_ofFn, List.map_ofFn, Function.comp_def,
    encodeMatrix, OAI.CurrentKS.Input.encode, row_spec]
  rfl

end ThinTrees.Discrepancy.KS
