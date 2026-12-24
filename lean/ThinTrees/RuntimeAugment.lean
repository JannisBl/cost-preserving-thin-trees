module

public import ThinTrees.RuntimeCutMasks
public import ThinTrees.CostAugment
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public section

/-! # Binary basis completion

The argument order is the point, the mask of the tree T and the mask of
the independent set I. Scan the set bits of T in increasing edge order.
The accumulator always has the original length of I, even on malformed
inputs. The independence machine sees the point and the proposed mask.
-/

namespace ThinTrees.Runtime
open Turing.MultiTapeTM ComputableInPolyTime Marginal

abbrev AugmentInput := Point × List Bool × List Bool
abbrev encAugment := encProd encPoint (encProd encBits encBits)

namespace Augmentation

def edges (T : List Bool) : List ℕ :=
  (List.range T.length).filter fun i => T.getD i false

def proposal (I : List Bool) (i : ℕ) : List Bool :=
  (List.range I.length).map fun j => (j == i) || I.getD j false

def accept (test : Point × List Bool → Bool) (z : Point) (I : List Bool) (i : ℕ) :=
  let J := proposal I i
  if test (z,J) then J else I

theorem edges_time : ComputableInPolyTime edges encBits (encList encUnary) :=
  filterWithInput (test := fun (T : List Bool) i => T.getD i false) (range.comp length_bits)
    (bitsGetDWithInput (fst _ _) (snd _ _) false)

theorem proposal_time :
    ComputableInPolyTime (fun p : List Bool × ℕ => proposal p.1 p.2)
      (encProd encBits encUnary) encBits := by
  have hx := fst (encProd encBits encUnary) encUnary
  have hj := snd (encProd encBits encUnary) encUnary
  exact (bits_encList_polyTime encBool).2.comp
    (listTabulate (g := fun p : List Bool × ℕ => fun j => (j == p.2) || p.1.getD j false)
      (length_bits.comp (fst _ _))
      (bool_or.comp ((unary_beq hj hx.snd').prod (bitsGetDWithInput hx.fst' hj false))))

theorem accept_time {test : Point × List Bool → Bool}
    (ht : ComputableInPolyTime test (encProd encPoint encBits) encBool) :
    ComputableInPolyTime (fun p : (Point × List Bool) × ℕ => accept test p.1.1 p.1.2 p.2)
      (encProd (encProd encPoint encBits) encUnary) encBits := by
  have hx := fst (encProd encPoint encBits) encUnary
  have hJ := proposal_time.comp (hx.snd'.prod (snd _ _))
  exact (ht.comp (hx.fst'.prod hJ)).ite hJ hx.snd'

theorem accept_length (test : Point × List Bool → Bool) (z : Point) (I : List Bool) (i : ℕ) :
    (accept test z I i).length = I.length := by
  simp only [accept]
  split <;> simp [proposal]

variable {m : ℕ}

theorem edges_mask (T : Label m) :
    edges (maskOf T) = (T.sort (· ≤ ·)).map Fin.val := by
  rw [edges,mask_length]
  apply List.SortedLT.eq_of_mem_iff
  · exact List.sortedLT_iff_pairwise.mpr (List.pairwise_lt_range.filter _)
  · exact List.sortedLT_iff_pairwise.mpr
      ((List.sortedLT_iff_pairwise.mp T.sortedLT_sort).map Fin.val fun _ _ h => h)
  intro j
  simp only [List.mem_filter,List.mem_range,List.mem_map,Finset.mem_sort]
  constructor
  · rintro ⟨hj,h⟩
    let i : Fin m := ⟨j,hj⟩
    exact ⟨i, by simpa only [mask_lookup,decide_eq_true_eq] using (show (maskOf T).getD i.val false = true from h), rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.isLt, by rw [mask_lookup,decide_eq_true hi]⟩

theorem proposal_mask (I : Label m) (i : Fin m) :
    proposal (maskOf I) i.val = maskOf (insert i I) := by
  rw [proposal, mask_length,tabulate_eq]
  refine congrArg List.ofFn (funext fun j => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,beq_iff_eq,Fin.val_inj,mask_lookup,decide_eq_true_eq,Finset.mem_insert]

theorem grow_eq (z : Point) {test : Point × List Bool → Bool} {g : Label m → Bool}
    (h : ∀ S, test (z, maskOf S) = g S) (L : List (Fin m)) (I : Label m) :
    (L.map Fin.val).foldl (accept test z) (maskOf I) = maskOf (CostLP.grow g L I) := by
  induction L generalizing I with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons,List.foldl_cons,accept,proposal_mask,h,CostLP.grow]
    split <;> exact ih _

end Augmentation

open Augmentation

def augment (test : Point × List Bool → Bool) (p : AugmentInput) :=
  (edges p.2.1).foldl (accept test p.1) p.2.2

theorem augment_time {test : Point × List Bool → Bool}
    (ht : ComputableInPolyTime test (encProd encPoint encBits) encBool) :
    ComputableInPolyTime (augment test) encAugment encBits := by
  have hms := snd encPoint (encProd encBits encBits)
  refine foldlWith_inv (step := accept test) (fst _ _) (edges_time.comp hms.fst')
    hms.snd' (accept_time ht) (fun p I => I.length = p.2.2.length) (fun p => rfl)
    (fun p I i _ hi => (accept_length _ _ _ _).trans hi) hms.snd'.polyBounded_length
    (fun _ _ hi => hi.le)

theorem augment_eq {m : ℕ} (z : Point) {test : Point × List Bool → Bool} {g : Label m → Bool}
    (h : ∀ S, test (z, maskOf S) = g S) (T I : Label m) :
    augment test (z,maskOf T,maskOf I) = maskOf (CostLP.augment g I T) := by
  rw [augment,edges_mask,grow_eq z h]
  rfl

end ThinTrees.Runtime
