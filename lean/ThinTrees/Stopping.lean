module

public import ThinTrees.TreeHalving

@[expose] public section

/-! # Implementing the halving cutoff without its numerical value

An attempt keeps the current trees available and either reports failure
or supplies a subpacking. Only the analysis refers to K. The iteration
tests the packing sizes and has at most ⌊log₂ t⌋ transitions.
-/

noncomputable section
namespace ThinTrees.Pack
variable {n m t : ℕ} {G : Graph n m} {x : EdgeVec m}

structure Subpacking (T : Pack G x t) where
  r : ℕ
  pack : Pack G x r
  subset : ∀ s, pack.load s ≤ T.load s

abbrev Attempt (G : Graph n m) (x : EdgeVec m) :=
  ∀ t, (T : Pack G x t) → Option (Subpacking T)

variable (step : Attempt G x)

/-- Test the rational lower and upper bounds on the number of new trees. -/
def execute : ℕ → ∀ (t : ℕ), 0 < t → Pack G x t → ↥(G.faceBases x)
  | 0,_,ht,T => T ⟨0,ht⟩
  | k+1,t,ht,T =>
    if t ≤ 1 then T ⟨0,ht⟩
    else match step t T with
    | none => T ⟨0,ht⟩
    | some U =>
      if h : 0 < U.r ∧ t ≤ 4 * U.r ∧ 2 * U.r ≤ t then
        execute k U.r h.1 U.pack
      else T ⟨0,ht⟩

theorem execute_subset (k t : ℕ) (ht : 0 < t) (T : Pack G x t) (s : Fin n → Bool) :
    mass G s (incidence (execute step k t ht T).val) ≤ T.load s := by
  induction k generalizing t with
  | zero => exact T.single_le _ s
  | succ k ih =>
    rw [execute]
    split
    · exact T.single_le _ s
    cases step t T with
    | none => exact T.single_le _ s
    | some U =>
      dsimp only
      split
      · exact (ih _ _ U.pack).trans (U.subset s)
      exact T.single_le _ s

def SucceedsAbove (K : ℕ) (A : ℝ) : Prop :=
  ∀ t, K < t → ∀ T : Pack G x t, ∃ U : Subpacking T, step t T = some U ∧
    ∃ u : ℝ, 0 < U.r ∧ 2*U.r ≤ t ∧ 0 ≤ u ∧ u ≤ 1/4 ∧ u ≤ A * rate t ∧
      (1/2-u) * t ≤ U.r ∧ ∀ s, U.pack.load s ≤ (1/2+u) * T.load s

theorem procedure (repack : Repacking) :
    ∃ (K : ℕ) (A : ℝ), 1 ≤ K ∧ 0 ≤ A ∧
      ∀ {n m : ℕ} (G : Graph (n+1) m) (x : EdgeVec m), x ∈ G.poly →
        ∃ step : Attempt G x, SucceedsAbove step K A := by
  classical
  obtain ⟨K,A,hK,hA,h⟩ := repack
  refine ⟨K,A,hK,hA,?_⟩
  intro n m G x hx
  have hs (t) (ht : K < t) (T : Pack G x t) : ∃ U : Subpacking T,
      ∃ u : ℝ, 0 < U.r ∧ 2*U.r ≤ t ∧ 0 ≤ u ∧ u ≤ 1/4 ∧ u ≤ A * rate t ∧
        (1/2-u) * t ≤ U.r ∧ ∀ s, U.pack.load s ≤ (1/2+u) * T.load s := by
    obtain ⟨r,V,u,hr,hsize,hu,hu',ha,hc,hcut⟩ := h G x hx t ht T
    have hsub (s) := (hcut s).trans (mul_le_of_le_one_left (T.nonneg s)
      (show 1/2+u ≤ 1 by linarith))
    exact ⟨⟨r,V,hsub⟩,u,hr,hsize,hu,hu',ha,hc,hcut⟩
  let next : Attempt G x := fun t T => if ht : K < t then some (hs t ht T).choose else none
  refine ⟨next,fun t ht T => ⟨_,?_,(hs t ht T).choose_spec⟩⟩
  simp [next,ht]


theorem execute_bound {K : ℕ} {A : ℝ} (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hstep : SucceedsAbove step K A) (k t : ℕ) (ht : 0 < t)
    (hk : Nat.log 2 t ≤ k) (T : Pack G x t) (s : Fin n → Bool) :
    mass G s (incidence (execute step k t ht T).val) ≤
      K * envelope A t * (T.load s / t) := by
  induction k generalizing t <;> (
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    by_cases hstop : t ≤ K
    · refine (execute_subset step _ _ ht T s).trans ?_
      have hr : rate t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast ht) (by norm_num)
      have hb : 0 ≤ 8 * A / (ratio-1) := div_nonneg (by positivity) (sub_nonneg.mpr ratio_gt.le)
      have he : 1 ≤ envelope A t := Real.one_le_exp (mul_nonneg hb (sub_nonneg.mpr hr))
      have hkt : (t:ℝ) ≤ K * envelope A t :=
        (Nat.cast_le.mpr hstop).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) he)
      rw [← mul_div_assoc, le_div_iff₀ ht', mul_comm (T.load s)]
      exact mul_le_mul_of_nonneg_right hkt (T.nonneg s)
    have hlarge : 2 ≤ t := by omega
    have hlog := Nat.log_of_one_lt_of_le (by decide : 1 < 2) hlarge
    try omega)
  · rename_i k ih
    obtain ⟨U,hU,u,hr,hs,hu,hu',ha,hc,hcut⟩ := hstep t (by omega) T
    have hsize : t ≤ 4 * U.r := by
      have hq : (t:ℝ) ≤ 4 * U.r := by nlinarith
      exact_mod_cast hq
    rw [execute,ite_eq_right (by omega : ¬ t ≤ 1),hU]
    dsimp only
    rw [dite_eq_left (show 0 < U.r ∧ t ≤ 4 * U.r ∧ 2 * U.r ≤ t from ⟨hr,hsize,hs⟩)]
    have hlog' : Nat.log 2 U.r ≤ Nat.log 2 (t/2) := Nat.log_mono_right (by omega)
    refine (ih U.r hr (by omega) U.pack).trans ?_
    have hpos : 0 < envelope A U.r := Real.exp_pos _
    refine (mul_le_mul_of_nonneg_left (average_le T U.pack ht hr hu hu' ha hc s (hcut s))
      (by positivity)).trans ?_
    rw [← mul_assoc, mul_assoc (K:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (envelope_step hA hr hs) (Nat.cast_nonneg _))
      (div_nonneg (T.nonneg s) ht'.le)

end ThinTrees.Pack

namespace ThinTrees
theorem face_of_repacking (nw : TreePackingTheorem)
    (prod : ∀ {n m : ℕ} (G : Graph (n+1) m) (x : EdgeVec m), x ∈ G.poly → Nonempty (Product G x))
    (repack : Repacking) : FacePreservingTree := by
  obtain ⟨K,A,hK,hA,proc⟩ := Pack.procedure repack
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  let B := 8 * A / (ratio-1)
  have hb : 0 ≤ B := div_nonneg (by positivity) (sub_nonneg.mpr ratio_gt.le)
  refine ⟨K * Real.exp B * 2, by positivity, ?_⟩
  intro n m hn
  cases n with
  | zero => omega
  | succ n =>
    intro G x hx
    by_cases hm : m = 0
    · subst m
      have hf := G.mem_face hx
      rw [G.face_hull] at hf
      obtain ⟨_,T,ht,rfl⟩ := convexHull_nonempty_iff.mp ⟨x,hf⟩
      exact ⟨T,ht,fun s _ => by simp [Graph.cut]⟩
    obtain ⟨step,hstep⟩ := proc G x hx
    obtain ⟨P⟩ := prod G x hx
    obtain ⟨T,hT⟩ := P.initial nw
    let W := Pack.execute step (Nat.log 2 m) m (by omega) T
    have hw := Pack.execute_bound step hK hA hstep (Nat.log 2 m) m (by omega) le_rfl T
    refine ⟨W.val,W.property,?_⟩
    intro s _
    have hp := mass_nonneg G s (G.nonneg hx)
    have hinit : T.load s / m ≤ 2 * mass G s x := by
      rw [div_le_iff₀ (by positivity), mul_comm _ (m:ℝ), ← mul_assoc,
        mul_comm (m:ℝ) 2, mass, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => (Nat.cast_le.mpr (hT e)).trans (copies_le x (G.nonneg hx) e)
    have henv : envelope A m ≤ Real.exp B :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hb (sub_le_self _ (rate_nonneg m)))
    apply (hw s).trans
    rw [mul_assoc _ 2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left henv hK'.le) hinit
      (div_nonneg (T.nonneg s) (Nat.cast_nonneg _)) (by positivity)

end ThinTrees
