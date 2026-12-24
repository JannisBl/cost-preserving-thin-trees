module

public import ThinTrees.FormPrice

@[expose] public section

/-! # Choosing the best pair response from the separated classes -/

noncomputable section
namespace ThinTrees.Form
open Matrix Finset
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

/-- The estimate from the marked-record lemma, with the ball constant fixed. -/
def MarkedEstimate (K : ℝ) : Prop :=
  ∀ {I F V E : Type} [Fintype I] [Fintype F] [Fintype E] [DecidableEq I] [DecidableEq F]
    {M : Marked.Instance I F V}, ∀ h : M.Geometry, h.selection.Passes → M.BallTests 100 → M.Copies E →
    ∃ z, M.Certificate z ∧ ∑ i, M.r i ≤ K * (M.W + (M.D + M.form z M.d) / M.κ)

structure Class (P : Pool T) (Y : Mat n) (ε : ℝ) (w : P.Edge → ℝ) where
  I : Type
  [finite : Fintype I]
  M : Marks P I
  geom : M.Geometry
  marks : P.Marks M
  load : M.A = T.load
  k : M.κ = (kappa t : ℝ)
  metric : M.d = dist Y ε
  length_eq : M.D = length T M.d
  distinct : ∀ i, M.x i ≠ M.y i
  radius : ∀ i, M.r i ≤ highest P w (M.color i)

attribute [instance] Class.finite

variable {P : Pool T} {Y : Mat n} {ε : ℝ} {w : P.Edge → ℝ} {K C : ℝ}

def Class.cost (F : Class P Y ε w) := ∑ i, F.M.r i

/-- Price accounting from the small marks, removed clusters and remaining classes. -/
structure Classes (P : Pool T) (Y : Mat n) (ε : ℝ) (w : P.Edge → ℝ) (C : ℝ) where
  count : ℕ
  few : (count : ℝ) ≤ C * gamma t
  items : Fin count → Class P Y ε w
  account : ∑ e, w e ≤ length T (dist Y ε) / 2 +
    20 * gamma t * (C * gamma t * Real.log (2 * gamma t) * length T (dist Y ε) / t +
      ∑ j, (items j).cost)

theorem pair_integral (a b : Vertex n) : OnGrid 1 (pair a b) := by
  have h (c : Vertex n) (i : Fin n) : Clears 1 (Frame.unitAt ℝ c i) := by
    cases c using Fin.cases with
    | zero => exact (Clears.zero 1)
    | succ j =>
      by_cases he : i = j
      · simpa [Frame.unitAt, he] using (Clears.one 1)
      · simpa [Frame.unitAt, Pi.single_eq_of_ne he] using (Clears.zero 1)
  exact fun i j => ((h a i).sub (h b i)).mul_int ((h a j).sub (h b j))

theorem tri_integral (a b c d : Vertex n) : OnGrid 1 (tri a b c d) :=
  ((pair_integral a b).sub (pair_integral a c)).sub (pair_integral b d)

theorem lap_grid (T : Pack G x t) (d : ℕ) : OnGrid d T.lap := by
  unfold Pack.lap Frame.S Frame.form
  exact OnGrid.sum fun e _ =>
    (pair_integral (G.src e) (G.dst e)).smul (Clears.nat _ _)

theorem Class.Z_grid (F : Class P Y ε w) {z : F.I → F.I → ℝ} (hz : F.M.Certificate z) :
    OnGrid (denominator (Fintype.card P.Edge)) (Z F.M z) := by
  unfold Z
  refine OnGrid.sum fun i _ => OnGrid.sum fun j _ =>
    (tri_integral _ _ _ _).smul ?_
  rcases hz.scale i j with h | ⟨k,hk,h⟩
  · rw [h]; exact Clears.zero _
  rw [h, Marked.Instance.coefficient, F.k]
  exact Clears.matching (hk.trans (marks_card P F.M F.marks)) _

/-- The bounds independent of the choice of class. -/
structure Candidate (P : Pool T) (L : Mat n) : Prop where
  grid : OnGrid (denominator (Fintype.card P.Edge)) L
  symm : L.IsHermitian
  cuts : ∀ s, ground s ⬝ᵥ L *ᵥ ground s ≤ 21 * T.load s
  entries : ∀ i j, |L i j| ≤ 6 * Fintype.card P.Edge * (kappa t : ℝ)

theorem load_nn (T : Pack G x t) (s : Vertex n → Bool) :
    0 ≤ T.load s := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem candidate_zero (P : Pool T) : Candidate P 0 where
  grid := OnGrid.zero _
  symm := isHermitian_zero
  cuts s := by simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 21) (load_nn T s)
  entries i j := by simp only [Matrix.zero_apply,abs_zero]; positivity

/-- Each class tests the matching obtained from its maximizing groups
and cyclic shifts. All queries for the resulting form use these same pairs. -/
def Class.Passed (F : Class P Y ε w) : Prop := by
  classical
  exact F.geom.selection.Passes ∧ F.M.BallTests 100

def Classes.Passed (F : Classes P Y ε w C) := ∀ j, (F.items j).Passed

theorem Classes.pass_of_tested (F : Classes P Y ε w C) (ht : P.Tested) : F.Passed := by
  classical
  intro j
  obtain ⟨hp,hb⟩ := ht _ (F.items j).marks (F.items j).load (F.items j).k
  exact ⟨hp.passes (F.items j).geom.selection, hb⟩

theorem Class.certificate (F : Class P Y ε w) (ht : F.Passed) (hw : ∀ e, 0 ≤ w e)
    (hε : 0 ≤ ε) (hk : 0 ≤ K) (estimate : MarkedEstimate K) :
    ∃ L : Mat n, Candidate P L ∧ F.cost ≤ K * (Hstar P w +
      (length T (dist Y ε) + (Y * L).trace) / (kappa t : ℝ)) := by
  classical
  obtain ⟨hp,hb⟩ := ht
  obtain ⟨z,hz,hs⟩ := estimate F.geom hp hb (makeCopies P F.M F.load F.length_eq)
  refine ⟨Z F.M z,⟨F.Z_grid hz,Z_symm _ _,?_,?_⟩,?_⟩
  · intro s
    rw [Z_cut,← F.load]
    exact hz.cuts s
  · intro i j
    have hh := Z_entry F.M hz i j
    rw [F.k] at hh
    have hc : (Fintype.card F.I : ℝ) ≤ 2 * Fintype.card P.Edge :=
      by exact_mod_cast marks_card P F.M F.marks
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (Nat.cast_nonneg _))
  · rw [F.k,F.length_eq,F.metric] at hs
    refine hs.trans ?_
    gcongr
    · exact W_bound P F.M hw F.radius
    · rw [← F.metric]
      exact Z_gain _ hz _ hε F.metric F.distinct

/-- Include zero before maximizing. In particular no nonemptiness assumption
is needed on the family of quotient graphs or on the marks. -/
theorem Classes.best (F : Classes P Y ε w C) (ht : F.Passed) (hw : ∀ e, 0 ≤ w e)
    (hε : 0 ≤ ε) (hk : 0 ≤ K) (estimate : MarkedEstimate K)
    (hd : 0 ≤ length T (dist Y ε)) :
    ∃ L : Mat n, Candidate P L ∧ 0 ≤ (Y * L).trace ∧
      ∑ e, w e ≤ length T (dist Y ε) / 2 + 20 * gamma t *
        (C * gamma t * Real.log (2 * gamma t) * length T (dist Y ε) / t +
          C * gamma t * (K * (Hstar P w + (length T (dist Y ε) + (Y * L).trace) /
            (kappa t : ℝ)))) := by
  choose L hc hs using fun j => (F.items j).certificate (ht j) hw hε hk estimate
  let A : Option (Fin F.count) → Mat n := fun j => j.elim 0 L
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (Y * A i).trace) univ_nonempty
  have h0 : 0 ≤ (Y * A j).trace := by simpa [A] using hj none (mem_univ _)
  refine ⟨A j,?_,h0,F.account.trans ?_⟩
  · cases j with
    | none => exact candidate_zero _
    | some i => exact hc i
  have hp := Hstar_nn P hw
  gcongr
  calc
    _ ≤ ∑ _i : Fin F.count, K * (Hstar P w + (length T (dist Y ε) + (Y * A j).trace) /
        (kappa t : ℝ)) := by
      refine sum_le_sum fun i _ => (hs i).trans ?_
      gcongr
      exact hj (some i) (mem_univ _)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right F.few (by positivity)

end ThinTrees.Form
