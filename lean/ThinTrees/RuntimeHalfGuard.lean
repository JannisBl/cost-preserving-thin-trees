module

public import ThinTrees.RuntimeMoveLoop

@[expose] public section

/-! # Admissibility of an odd-set halving call

The tree walk has already supplied a list containing each endpoint
once. Test the remaining conditions directly on binary data. -/

namespace ThinTrees.Runtime.Halving
open Marginal PrizeAlgorithm Midpoint MoveSearch
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary

abbrev Test := ℕ × List Bool × List ℚ × ℚ
abbrev encTest := encProd encNat (encProd encBits (encProd encVec encRat))

def valid (x : Test) :=
  let l := Augmentation.edges x.2.1
  let ε := x.2.2.2
  decide (1 ≤ x.1) && decide (0 < l.length) &&
    l.all (fun i => decide (0 < x.2.2.1.getD i 0)) &&
    decide (0 < ε) && decide (ε ≤ 1/16)

theorem valid_time : ComputableInPolyTime valid encTest encBool := by
  have h := id' (encIn := encTest)
  have hl := Augmentation.edges_time.comp h.snd'.fst'
  have he := h.snd'.snd'.snd'
  have hp := rat_lt' (const 0) (listGetDWithInput (fst encVec encUnary) (snd encVec encUnary) 0)
  have ht := allWith hp h.snd'.snd'.fst' hl
  exact bool_and' (bool_and' (bool_and' (bool_and' (binary_le' (const 1) h.fst')
    (unary_lt' (const 0) hl.length_list')) ht) (rat_lt' (const 0) he)) (rat_le' he (const (1/16)))

variable {m : ℕ} {O : Label m} {l : List (Ends m)}

theorem valid_iff (b : ℕ) (p : QVector m) (ε : ℚ) (hl : ListsPairs O l) :
    valid (b,maskOf O,List.ofFn p,ε) = true ↔ Inputs b O l p ε := by
  simp only [valid,Augmentation.edges_mask,List.length_map,Finset.length_sort,Finset.card_pos,
    List.all_eq_true,List.mem_map,Finset.mem_sort,Bool.and_eq_true,decide_eq_true_eq,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,lookup,Inputs,hl,true_and,and_assoc]
  rw [← show ((1/16:ℚ):ℝ) = 1/16 by norm_num]
  norm_cast

variable {F D : Type}
  (A : Program (↥O × Bool) ↥O F D)

theorem program_data {ord : Active.Order O} (hs : A.RootSetup ord)
    (hl : ∀ e, A.left e = (e,false)) (hr : ∀ e, A.right e = (e,true)) (R : Label m) :
    A.Data (signs O R) := by
  refine ⟨hs.eps_le,?_,hs.grid_max,hs.bin_pos,hl,hr,?_⟩
  · intro e
    refine ⟨hs.prizes e,?_⟩
    rw [← hs.normalized]
    exact Finset.single_le_sum (fun i _ => A.prize_nn i) (Finset.mem_univ _)
  intro e
  unfold signs
  split <;> simp

theorem coeffs (h : RationalData A) : Threshold.Coeffs A :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

end ThinTrees.Runtime.Halving
