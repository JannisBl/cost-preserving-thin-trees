module

public import ThinTrees.ExecAdaptiveCost

@[expose] public section

/-! # Deterministic halving against every supplier of free moves

The same binary machines choose the signs online, certify the terminal
prize and cuts, and replay any completed transcript. Each bound charges
only the halving algorithm, as the moves are supplied from outside.
-/

namespace ThinTrees.ExecAdaptive
open ThinTrees.Runtime Runtime.ExecPrize Marginal PrizeAlgorithm MoveSearch
open Turing.MultiTapeTM

/-- The cut bound holds at every positive integer `b`. Only the prize
bound requires `Λ₀ ≤ b`. -/
def SpecificationAt (M : DenseLP.Machine) (Λ₀ : ℕ) : Prop :=
  ∀ {m b n : ℕ} {O : Label m} {l : List (Ends m)}
      {p : QVector m} {ε : ℚ} (hi : Inputs b O l p ε),
    (∀ i, 0 ≤ (p i : ℝ)) → ε⁻¹ ≤ (n:ℚ) →
    let x := input b O l p ε n
    let est := estimator M hi
    start x = (maskOf O,maskOf (∅ : Label m)) ∧
    (∀ (U R : Label m) (t : Trial m),
      respond M x (maskOf U,maskOf R) (Rank.choice t) =
        (maskOf (rest U t),maskOf (selected est U R t))) ∧
    (∀ ok, Moves ok O ∅ → ∃ L R, Path est O ∅ L R ∧ ok R) ∧
    ∀ L R, Path est O ∅ L R → L.length ≤ O.card ∧ L.length ≤ m ∧ R ⊆ O ∧
      ∃ J ⊆ R, close M (x,maskOf (∅ : Label m),maskOf R) = maskOf J ∧
        run M (x,L.map Rank.choice) = maskOf J ∧ (Λ₀ ≤ b →
          (1/2-(ε:ℝ)) * cost (real p) (incidence O) ≤ cost (real p) (incidence J)) ∧
        HalfCuts l O J ε (b / (ε:ℝ)^20)

def Specification (M : DenseLP.Machine) : Prop :=
  ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ SpecificationAt M Λ₀

theorem half (M : DenseLP.Machine) (hls : SpannerInput) :
    Costed M ∧ RunsInPolyTime encRecord encBits (run M) ∧ Specification M := by
  obtain ⟨Λ₀,h₀,h⟩ := correct M hls
  refine ⟨total M,run_time M,Λ₀,h₀,?_⟩
  intro m b n O l p ε hi hp hn x est
  refine ⟨start_eq,respond_eq M hi hn,fun _ moves => exists_path est moves,?_⟩
  intro L R path
  obtain ⟨hR,J,hJ,rfl,hpr,hcut⟩ := h hi hp path
  exact ⟨path.length,path.length.trans ((Finset.card_le_univ _).trans (Fintype.card_fin _).le),
    hR,_,hJ,close_eq M hi hn R,path.run_eq M hi hn,hpr,hcut⟩

end ThinTrees.ExecAdaptive
