module

public import ThinTrees.EntropySFM
public import ThinTrees.PrizeSolverWork

@[expose] public section

/-! # Instantiating the two integer submodular minimizers

The move search knows a bound on the rank objective from its denominator.
The entropy search learns its bound from the initial probes. Both use
one family of bounded integer minimizers. The numerical GLS and dKV
contracts stay separate.
-/

noncomputable section
namespace ThinTrees.PrizeAlgorithm
open MoveSearch Marginal Midpoint

/-- Only the numerical calls of the odd-sign routine. -/
structure NumericalOracles (m : ℕ) where
  tests {O : Label m} {G D : Type} : Program (↥O × Bool) ↥O G D → Tests m
  solve {O : Label m} {G D : Type} : Program (↥O × Bool) ↥O G D → Solver O
  gls {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O) : P.RootSetup ord →
    RationalData P → (∀ e, P.left e = (e,false)) → (∀ e, P.right e = (e,true)) →
    ∀ U R, P.GLS (signs O R) (free O U) (tests P U R)
  dkv {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O) : P.RootSetup ord →
    RationalData P → 1 ≤ P.C → ∀ R g, SDP.DKV P (signs O R) g (solve P R)

variable {m : ℕ} {p : ℕ → ℕ}

def SolverWork.Rates.withSFM (r : SolverWork.Rates) (hp : Time.Poly p) : SolverWork.Rates :=
  { r with sfm := EntropySFM.queries p, sfm_poly := EntropySFM.queries_poly hp }

namespace NumericalOracles

variable (N : NumericalOracles m) (P : ∀ m, ℕ → MinPlan m)
    (hP : ∀ m b, Minimizes (P m b) (p (m+b+1)) (2^b))

include hP in
theorem bounded (C : ℕ) : Minimizes (P m C.size) (p (m+C.size+1)) C := by
  have hh := hP m C.size
  have lift {f : Subsets m → ℤ} (h : ∀ X, |f X| ≤ (C:ℤ)) :
      ∀ X, |f X| ≤ ((2^C.size : ℕ):ℤ) :=
    fun X => (h X).trans (Int.ofNat_le.mpr (Nat.lt_size_self C).le)
  exact ⟨fun f hf hc => hh.correct f hf (lift hc),fun f hf hc => hh.calls f hf (lift hc)⟩

def oracles : Oracles m where
  queries k := p (m + (2*k*m).size + 1)
  searcher k := P m (2*k*m).size
  rank_min k := bounded P hP (2*k*m)
  minimize O := (EntropySFM.plan P ↥O).run
  entropy_min O := EntropySFM.correct hP ↥O
  tests := N.tests
  solve := N.solve
  gls := N.gls
  dkv := N.dkv

theorem rank : RankQueries (N.oracles P hP) p := fun _ => le_rfl

def minimization (hp : Time.Poly p) (r : SolverWork.Rates) (hr : r.sfm = EntropySFM.queries p) :
    SolverWork.Minimization (N.oracles P hP) r where
  plan O := EntropySFM.plan P ↥O
  computes _ := rfl
  bound O := by rw [hr]; exact EntropySFM.cost hP hp ↥O

end NumericalOracles
end ThinTrees.PrizeAlgorithm
