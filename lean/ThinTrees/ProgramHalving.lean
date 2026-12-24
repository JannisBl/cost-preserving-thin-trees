module

public import ThinTrees.ProgramGrid
public import ThinTrees.OptEstimator
public import ThinTrees.Halving
public import ThinTrees.MidpointTerminal

@[expose] public section

/-!
# From the three estimates on one program to deterministic halving

The estimate in `ValueApproximations` is a numerical accuracy guarantee. Its
existential proof uses the rational bisection from Lemma 3.6, with classical
threshold decisions to accommodate arbitrary real data.
-/

noncomputable section
namespace ThinTrees
open Midpoint

/-- The numerical part of the approximation contract in Lemma 3.6. -/
def ValueApproximations : Prop :=
  ∀ {m : ℕ} {O : Finset (Fin m)} {G B : Type} [Fintype G] [Fintype B]
    (P : Program (↥O × Bool) ↥O G B) (ord : Active.Order O), P.RootSetup ord →
    (∀ e, P.left e = (e, false)) → (∀ e, P.right e = (e, true)) →
    ∀ ν : ℝ, 0 < ν → ∃ q : Finset (Fin m) → Finset (Fin m) → ℚ,
      Accurate O P.costScore (fun U R => (q U R : ℝ)) ν

theorem exists_value_approximations : ValueApproximations := by
  intro m O G B _ _ P ord hsetup hl hr ν hν
  have hq (U R : Finset (Fin m)) : ∃ q : ℚ, |(q : ℝ) - P.costScore U R| ≤ ν := by
    have hd : P.Data (signs O R) := by
      refine ⟨hsetup.eps_le, ?_, hsetup.grid_max, hsetup.bin_pos, hl, hr, ?_⟩
      · intro e
        refine ⟨hsetup.prizes e, ?_⟩
        rw [← hsetup.normalized]
        exact Finset.single_le_sum (fun i _ => P.prize_nn i) (Finset.mem_univ _)
      · intro e
        simp only [signs]
        split <;> simp
    exact hd.real_estimate (free O U) hν
  choose q h using hq
  exact ⟨q, fun U R _ _ _ => h U R⟩

/-- Use precisely the same geometric grid, kernels and sign program for all four
fields of `Estimates`. Normalization and the ordered endpoint conversion happen
only once. -/
theorem halving_of_spanner_and_estimator (hls : SpannerInput) (hopt : ValueApproximations) : Halving := by
  obtain ⟨Λ₀, hlo, hroot⟩ := Program.root_bound hls
  refine ⟨Λ₀, hlo, fun Λ hΛ => half_of_estimates ?_⟩
  intro m O hO l hl p _ hpo ε he hu
  obtain ⟨ord, henergy⟩ := Active.order_exists hl
  have hp : 0 < cost p (incidence O) := by
    rw [cost_incidence]
    exact Finset.sum_pos hpo hO
  let normalized := fun e : ↥O => p e.val / cost p (incidence O)
  have hpos (e : ↥O) : 0 < normalized e := div_pos (hpo e.val e.property) hp
  have hunit : ∑ e, normalized e = 1 := by
    unfold normalized
    rw [← Finset.sum_div, ← Finset.sum_subtype O (fun _ => Iff.rfl) p,
      ← cost_incidence, div_self hp.ne']
  obtain ⟨G, B, fG, fB, P, hsetup, hnorm, hε, hC, hleft, hright⟩ :=
    Program.active_program ord normalized hpos hunit ε he hu Λ
  have hC' : 1 ≤ P.C := by
    rw [hC, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ he.le (by linarith : ε ≤ 1)).trans (by exact_mod_cast hΛ)
  have hc : (0:ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr hO
  obtain ⟨q, hq⟩ := hopt P ord hsetup hleft hright (ε^2 / (16 * O.card)) (by positivity)
  refine ⟨P.costScore, (fun U R => (q U R : ℝ)), P.canChoose, ?_, hq, ?_⟩
  · intro had
    have hf : free O O = Finset.univ := by ext i; simp [free]
    rw [Program.costScore, hf, ← hε]
    exact hroot Λ had P ord hsetup (by rw [hC, hε]) _
  · intro R hR
    have ht := P.terminal hO p hp (by rw [hnorm]; intro; rfl) hsetup.normalized hC'
      hleft hright l (by rw [hsetup.path]; exact henergy)
      (by rw [hsetup.path]; exact Active.path_bound ord) R hR
    rw [hε, hC] at ht
    exact ht

/-- Real existential guarantee. This does not bound the complexity of producing
the rational estimates or solving the deletion program. -/
theorem halving_of_spanner (hls : SpannerInput) : Halving :=
  halving_of_spanner_and_estimator hls exists_value_approximations

end ThinTrees
