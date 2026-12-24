module

public import ThinTrees.ExecTaylorTime
public import ThinTrees.ExecTaylorValid

@[expose] public section

/-! # Integer scheduling for one auxiliary-form attempt -/

namespace ThinTrees.Runtime.Series
open Turing.MultiTapeTM ComputableInPolyTime Refined Form
open Deletion.Round (first first_eq first_time)

def candidates (n t T : ℕ) :=
  (List.range (degree (n+t)+1)).filter fun a =>
    decide (0 < a ∧ 3*T ≤ a * inverseRate n t ∧ 32 * inverseRate n t ≤ 2^a)

def order (n t T : ℕ) := first (candidates n t T) (fun _ => 0) 0

theorem order_eq (n t T : ℕ) : order n t T = firstOrder n t T := by
  have hm (i : ℕ) : i ∈ candidates n t T ↔ i ∈ orders n t T := by
    simp only [orders,candidates,List.mem_filter,List.mem_range,decide_eq_true_eq,
      Finset.mem_filter,Finset.mem_range]
  unfold order firstOrder
  split
  · rename_i h
    apply first_eq _ _ _ _ ((hm _).mpr (Finset.min'_mem _ h)) (fun _ _ => le_rfl)
    exact fun i hi _ => Finset.min'_le _ i ((hm i).mp hi)
  · rename_i h
    have he : candidates n t T = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun i hi => h ⟨i,(hm _).mp hi⟩
    rw [he]; rfl

variable {X : Type} {enc : X ↪ List Bool} {n t e T : X → ℕ}

theorem rate_time (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun i => inverseRate (n i) (t i)) enc encUnary := by
  have hp := unary_succ.comp hn
  have hq := unary_add' (unary_add' (const 1) hp) (unary_mul' ht hn)
  exact unary_mul' (unary_mul' (const 10) ((unary_pow 2).comp hp))
    ((unary_pow 12).comp (unary_mul' (const 100) hq))

theorem ticks_time (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun i => ticks (n i) (t i) (e i)) enc encUnary :=
  unary_mul' (unary_mul' (const 16) (unary_mul' hn (unary_succ.comp he)))
    ((unary_pow 2).comp (rate_time hn ht))

theorem budget_time (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun i => boundQ (n i) (t i)) enc encRat := by
  have hq := unary_add' (unary_add' (const 1) (unary_succ.comp hn)) (unary_mul' ht hn)
  exact rat_pow' (rat_natCast.comp (unary_to_binary.comp (unary_mul' (const 100) hq))) (const 12)

theorem order_time (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hT : ComputableInPolyTime T enc encUnary) :
    ComputableInPolyTime (fun i => order (n i) (t i) (T i)) enc encUnary := by
  have h := fst enc encUnary
  have a := snd enc encUnary
  have r := (rate_time hn ht).comp h
  have d := degree_poly.unary.comp (unary_add' hn ht)
  have h₁ := unary_lt' (const 0) a
  have h₂ := unary_le' (unary_mul' (const 3) (hT.comp h)) (unary_mul' a r)
  have h₃ := binary_le' (unary_to_binary.comp (unary_mul' (const 32) r)) (binary_two_pow.comp a)
  unfold order
  refine first_time _ (unary_le' (fst _ _) (snd _ _)) ?_ (const 0)
  exact filterWithInput (unary_range' (unary_succ.comp d))
    (ComputableInPolyTime.decide_and h₁ (ComputableInPolyTime.decide_and h₂ h₃))

end ThinTrees.Runtime.Series
