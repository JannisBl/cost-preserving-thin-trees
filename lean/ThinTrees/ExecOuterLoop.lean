module

public import ThinTrees.ExecOuterData

@[expose] public section

/-! # Relating the machine to the subpacking recursion

Choose proof witnesses for the trees already returned by the proposal.
The witnesses never enter the computation. The success estimate is
only required above the analysis threshold.
-/

namespace ThinTrees.Runtime.Outer
open Marginal
open Face (Trees trees choose choose_eq trees_first)

variable (f : Next) {K : ℕ} {C : ℝ} {n m : ℕ} {G : Graph (n+1) m} {z : QVector m}

theorem attempt (hK : 1 ≤ K) (h : Good f K C) (hz : real z ∈ G.poly) (hn : 0 < n) :
    ∃ a : Pack.Attempt G (real z), Pack.SucceedsAbove a K C ∧
      ∀ t, 1 < t → ∀ T : Pack G (real z) t,
        f (point G z,trees T) = (a t T).elim [] (fun V => trees V.pack) := by
  have opt (t : ℕ) (T : Pack G (real z) t) :
      ∃ u : Option (Pack.Subpacking T),
        (K < t → ∃ V, u = some V ∧ Progress C V) ∧
        (1 < t → f (point G z,trees T) = u.elim [] (fun V => trees V.pack)) := by
    by_cases ht : 1 < t
    · rcases h hz hn ht T with ⟨hf,hb⟩ | ⟨V,hf,hs⟩
      · exact ⟨none,fun hp => (Nat.not_lt.mpr hb hp).elim,fun _ => hf⟩
      exact ⟨some V,fun hk => ⟨V,rfl,hs hk⟩,fun _ => hf⟩
    exact ⟨none,fun hp => (ht (hK.trans_lt hp)).elim,fun hh => (ht hh).elim⟩
  choose a ha hb using opt
  exact ⟨a,fun t ht T => ha t T ht,fun t ht T => hb t T ht⟩

theorem stopped (p : Point) (l : Trees) (k : ℕ) :
    (step f p)^[k] (true,l) = (true,l) :=
  Function.iterate_fixed (by simp [step]) k

theorem loop_eq (a : Pack.Attempt G (real z))
    (hp : ∀ t, 1 < t → ∀ T : Pack G (real z) t,
      f (point G z,trees T) = (a t T).elim [] (fun V => trees V.pack))
    (k t : ℕ) (ht : 0 < t) (T : Pack G (real z) t) :
    ((step f (point G z))^[k] (false,trees T)).2.headD [] =
      maskOf (Pack.execute a k t ht T).val := by
  induction k generalizing t with
  | zero => exact trees_first T ht
  | succ k ih =>
    rw [Function.iterate_succ_apply,Pack.execute]
    by_cases hh : t ≤ 1
    · have hs : step f (point G z) (false,trees T) = (true,trees T) := by
        simp [step,hh]
      rw [hs,stopped,ite_eq_left hh]
      exact trees_first T ht
    have hs : step f (point G z) (false,trees T) =
        choose (trees T) ((a t T).elim [] fun V => trees V.pack) := by
      simp [step,hh,hp t (not_le.mp hh) T]
    rw [hs,ite_eq_right hh]
    cases a t T with
    | none =>
      have he : choose (trees T) [] = (true,trees T) := by simp [choose]
      rw [Option.elim_none,he,stopped]
      exact trees_first T ht
    | some V =>
      rw [Option.elim_some,choose_eq]
      by_cases h : 0 < V.r ∧ t ≤ 4*V.r ∧ 2*V.r ≤ t
      · rw [ite_eq_left h]
        exact (ih V.r h.1 V.pack).trans (by simp only [dite_eq_left h])
      rw [ite_eq_right h,stopped]
      simp only [dite_eq_right h]
      exact trees_first T ht

end ThinTrees.Runtime.Outer
