module

public import OAI.Combinatorics.ThinTrees.Encoding.Specification
public import ThinTrees.KSStack
public import ThinTrees.RuntimeCutMasks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

@[expose] public section

/-! # The explicit multigraph interface to OpenAI's strong thin tree machine

The model and the polynomial clock are those of the matrix signing machine.
An explicit input permits parallel edges. Its output lists their binary indices,
which we convert to a membership mask in the original order. -/

namespace ThinTrees.Runtime.StrongMachine
open OAI OAI.StrongThinTree
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Data := GraphData × ℕ
abbrev encData := encProd encGraphData encNat

def data {n m} (G : MultiGraph n m) (k : ℕ) : Data :=
  ((n,List.ofFn fun e => ((G.left e).val,(G.right e).val)), k)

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

/-- The two encodings use opposite delimiter bits. Complement the entire
word before splitting it, then complement each payload to restore the bits. -/
private def flipBits (w : List Bool) := w.map Bool.not

private theorem flip_time : ComputableInPolyTime flipBits encBits encBits :=
  bitsMapWithInput (f := fun _ => Bool.not) id' (bool_not.comp (snd _ _))

private theorem flip_flip (w : List Bool) : flipBits (flipBits w) = w := by
  simp [flipBits,Function.comp_def]

private theorem flip_frame (w : List Bool) :
    flipBits (CurrentKS.frame w) = Cslib.Encoding.delimit (flipBits w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: (!b) :: flipBits (CurrentKS.frame w) =
      true :: (!b) :: Cslib.Encoding.delimit (flipBits w)
    rw [ih]

private theorem nat_time : ComputableInPolyTime CurrentKS.encodeNat encNat encBits := by
  have hd : ComputableInPolyTime Computability.encodeNat encNat encBits :=
    of_eq fun n => digits n
  exact (flip_time.comp (ComputableInPolyTime.delimit.comp (flip_time.comp hd))).of_enc_eq
    fun n => by simp only [Function.comp_apply,CurrentKS.encodeNat,← flip_frame,flip_flip]

private def decode (w : List Bool) : List ℕ :=
  (frames (flipBits w)).map (fun v => ofBits (flipBits v))

private theorem decode_time :
    ComputableInPolyTime decode encBits (encList encNat) :=
  (bitsToNat.comp flip_time).map.comp (computableInPolyTime_frames.comp flip_time)

private theorem decode_eq {m : ℕ} (es : List (Fin m)) :
    decode (es.flatMap fun e => CurrentKS.encodeNat e.val) = es.map Fin.val := by
  induction es with
  | nil => simp [decode,flipBits]
  | cons e es ih =>
    have h (u v : List Bool) : flipBits (u ++ v) = flipBits u ++ flipBits v := List.map_append
    simp only [List.flatMap_cons,decode,h,CurrentKS.encodeNat,flip_frame,frames_delimit_append,
      List.map_cons,flip_flip,digits,encNat_apply,ofBits,Nat.foldr_bit_bits]
    simpa only [decode,CurrentKS.encodeNat,digits,encNat_apply,ofBits] using
      congrArg (List.cons e.val) ih

private def encode (p : Data) : List Bool :=
  false :: (CurrentKS.encodeNat p.1.1 ++ CurrentKS.encodeNat p.1.2.length ++
    CurrentKS.encodeNat p.2 ++ (p.1.2.map fun e =>
      CurrentKS.encodeNat e.1 ++ CurrentKS.encodeNat e.2).flatten)

private theorem encode_time : ComputableInPolyTime encode encData encBits := by
  have g := fst encGraphData encNat
  have he := bitsAppend (nat_time.comp (fst encNat encNat)) (nat_time.comp (snd encNat encNat))
  exact bitsCons (const false) (bitsAppend (bitsAppend
    (bitsAppend (nat_time.comp g.fst') (nat_time.comp g.snd'.length_list_binary'))
    (nat_time.comp (snd _ _))) (bitsFlatten (he.map.comp g.snd')))

private def mask (p : Data × List ℕ) :=
  (List.range p.1.1.2.length).map fun i => p.2.any fun j => decide (j = i)

private theorem mask_time : ComputableInPolyTime mask (encProd encData (encList encNat)) encBits := by
  have hp := fst (encProd encData (encList encNat)) encUnary
  have hi := snd (encProd encData (encList encNat)) encUnary
  unfold mask
  apply mapToBitsWithInput (unary_range' (fst encData (encList encNat)).fst'.snd'.length_list')
  apply anyWithInput hp.snd'
  exact (snd _ encNat).decide_eq' (unary_to_binary.comp (hi.comp (fst _ encNat)))

private theorem mask_eq {n m} (G : MultiGraph n m) (k : ℕ) (es : List (Fin m)) :
    mask (data G k,es.map Fin.val) = maskOf es.toFinset := by
  simp only [mask,data,List.length_ofFn,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,← Fin.ext_iff]

theorem obtain_machine (h : AlgorithmicThinTrees.AlgorithmicStrongThinTrees) :
    ∃ (C : ℝ) (f : Data → List Bool), 0 < C ∧ RunsInPolyTime encData encBits f ∧
      ∀ {n m : ℕ} (G : MultiGraph n m) (k : ℕ), 1 ≤ n → 1 ≤ k → G.EdgeConnected k →
        ∃ T : Finset (Fin m), f (data G k) = maskOf T ∧ AlgorithmicThinTrees.ThinTree C k G T := by
  obtain ⟨C,hC,M,a,d,_,hs⟩ := h
  let run (w : List Bool) := (M.run w (a * (w.length + 1)^d)).stacks M.outputStack
  refine ⟨C,fun p => mask (p,decode (run (encode p))),hC,?_,?_⟩
  · exact runs_iff.mpr (mask_time.comp
      (id'.prod (decode_time.comp ((KSStack.run_time M a d).comp encode_time))))
  intro n m G k hn hk hc
  let x : AlgorithmicThinTrees.ExplicitInput := ⟨n,m,k,G⟩
  have he : encode (data G k) = (AlgorithmicThinTrees.Input.explicit x).encode := by
    simp only [encode,data,List.length_ofFn,List.map_ofFn]
    rfl
  obtain ⟨es,_,hw,ht⟩ := (hs (.explicit x) ⟨hn,hk,hc⟩).2.1
  refine ⟨es.toFinset,?_,ht⟩
  dsimp only
  rw [he]
  change run (AlgorithmicThinTrees.Input.explicit x).encode =
    es.flatMap (fun e => CurrentKS.encodeNat e.val) at hw
  rw [hw,decode_eq,mask_eq]

end ThinTrees.Runtime.StrongMachine
