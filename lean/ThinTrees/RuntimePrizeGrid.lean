module

public import ThinTrees.RuntimeTransfer
public import ThinTrees.RuntimeValid
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

/-! # Initial grid and stopping tests of the half-prize search

Use binary rational comparisons throughout. Only the height of the
grid and the indices used to scan the prize vector are unary. -/

namespace ThinTrees.Runtime.PrizeSearch
open Marginal RuntimeMarginal PrizeAlgorithm Finset
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary

def total (q : SignedInput) := RuntimeEllipsoid.dot q.2 q.1.2

def liveMask (q : SignedInput) :=
  (List.range q.2.length).map fun i => decide (0 < q.2.getD i 0) && decide (0 < q.1.2.getD i 0)

def heavyMask (q : SignedInput) :=
  (List.range q.2.length).map fun i => decide (0 < q.1.2.getD i 0) &&
    decide (total q ≤ q.2.getD i 0)

def heightOf (q : SignedInput) := Nat.clog 2 (8 * (Augmentation.edges (liveMask q)).length)

def initial (q : SignedInput) :=
  (List.range q.2.length).map fun i =>
    if (liveMask q).getD i false then ⌊(2:ℚ)^(heightOf q) * q.1.2.getD i 0⌋₊ else 0

def singletonOf (s : List Bool) :=
  Augmentation.proposal (List.replicate s.length false) ((Augmentation.edges s).headD 0)

def pass (q : SignedInput) (s : List Bool) :=
  decide ((1-1/2)*total q ≤ (Blocks.filterVec s q.2).sum)

theorem total_time : ComputableInPolyTime total encSignedInput encRat :=
  RuntimeEllipsoid.dot_time (snd encPoint encVec) (fst encPoint encVec).snd'

theorem live_time : ComputableInPolyTime liveMask encSignedInput encBits := by
  have h := fst encSignedInput encUnary
  have hi := snd encSignedInput encUnary
  apply mapToBitsWithInput (range.comp (snd encPoint encVec).length_list')
  exact bool_and' (rat_lt' (const 0) (listGetDWithInput h.snd' hi 0))
    (rat_lt' (const 0) (listGetDWithInput h.fst'.snd' hi 0))

theorem heavy_time : ComputableInPolyTime heavyMask encSignedInput encBits := by
  have h := fst encSignedInput encUnary
  have hi := snd encSignedInput encUnary
  apply mapToBitsWithInput (range.comp (snd encPoint encVec).length_list')
  exact bool_and' (rat_lt' (const 0) (listGetDWithInput h.fst'.snd' hi 0))
    (rat_le' (total_time.comp h) (listGetDWithInput h.snd' hi 0))

theorem height_time : ComputableInPolyTime heightOf encSignedInput encUnary :=
  (unary_clog_const 2).comp (unary_mul' (const 8)
    (Augmentation.edges_time.comp live_time).length_list')

theorem floor_time : ComputableInPolyTime (fun q : ℚ => ⌊q⌋₊) encRat encNat := by
  refine (intBin_toNat.comp rat_floor).of_enc_eq fun q => ?_
  change encNat ⌊q⌋.toNat = encNat ⌊q⌋₊
  rw [Int.floor_toNat]

theorem initial_time : ComputableInPolyTime initial encSignedInput (encList encNat) := by
  have h := fst encSignedInput encUnary
  have hi := snd encSignedInput encUnary
  have hm := rat_mul' (rat_pow' (const 2) (height_time.comp h)) (listGetDWithInput h.fst'.snd' hi 0)
  apply mapWithInput (range.comp (snd encPoint encVec).length_list')
  exact (bitsGetDWithInput (live_time.comp h) hi false).ite (floor_time.comp hm) (const 0)

theorem singleton_time : ComputableInPolyTime singletonOf encBits encBits :=
  Augmentation.proposal_time.comp (((bitsReplicate false).comp length_bits).prod
    ((headD 0 (encA := encUnary)).comp Augmentation.edges_time))

theorem pass_time : ComputableInPolyTime (fun p : SignedInput × List Bool => pass p.1 p.2)
    (encProd encSignedInput encBits) encBool := by
  have h := fst encSignedInput encBits
  exact rat_le' (rat_mul' (const (1-1/2)) (total_time.comp h))
    (rat_sum.comp (Blocks.filter_time (snd _ _) h.snd'))

variable {n m : ℕ} (G : Graph n m) (z p : QVector m)

lemma total_eq : total (point G z,List.ofFn p) = value p z := by
  simp only [total,point,RuntimeEllipsoid.dot,RuntimeEllipsoid.zip_fn,List.map_ofFn,
    List.sum_ofFn,Function.comp_def,value]

lemma live_eq : liveMask (point G z,List.ofFn p) = maskOf (live p z) := by
  simp [liveMask,point,maskOf,live,tabulate_eq]

lemma heavy_eq : heavyMask (point G z,List.ofFn p) = maskOf (large p z) := by
  simp only [heavyMask,total_eq,List.length_ofFn,tabulate_eq]
  simp [point,maskOf,large]

lemma height_eq : heightOf (point G z,List.ofFn p) = height (1/2) (live p z).card := by
  rw [heightOf,live_eq,Augmentation.edges_mask,List.length_map,Finset.length_sort,height]
  have h (k : ℕ) : 4 * (k:ℚ) / (1/2) = ↑(8*k) := by push_cast; ring
  rw [h,Nat.ceil_natCast]

lemma initial_eq : initial (point G z,List.ofFn p) =
    List.ofFn (start p z (height (1/2) (live p z).card)) := by
  simp only [initial,List.length_ofFn,tabulate_eq,live_eq,height_eq]
  simp only [point,mask_lookup,decide_eq_true_eq,lookup]
  rfl

lemma singleton_eq (s : Label m) (h : s.Nonempty) :
    singletonOf (maskOf s) = maskOf {s.min' h} := by
  have he : (Augmentation.edges (maskOf s)).headD 0 = (s.min' h).val := by
    rw [Augmentation.edges,mask_length]
    exact Transfer.first_eq s h _ fun i => by simp only [mask_lookup,decide_eq_true_eq]
  rw [singletonOf,he,mask_length,← show maskOf (∅ : Label m) = List.replicate m false by
    simp [maskOf],Augmentation.proposal_mask]
  rfl

lemma pass_eq (s : Label m) : pass (point G z,List.ofFn p) (maskOf s) = accepts p z (1/2) s := by
  simp only [pass,total_eq,Blocks.filter_eq,List.sum_ofFn,accepts,CostLP.restrict]
  rw [← Finset.sum_filter]
  simp

end ThinTrees.Runtime.PrizeSearch
