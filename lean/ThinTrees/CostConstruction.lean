module

public import ThinTrees.CostAlgorithm
public import ThinTrees.CostSearch
public import ThinTrees.CostIndependence

@[expose] public section

/-! # Composition of the rational cost and marginal algorithms

Use the product of the face at x in all LPs. After each LP call,
the primal solution z may belong to a smaller face. Build its product
anew and use its independence test for both the prize algorithm
and the greedy completion.
-/

namespace ThinTrees.CostLP
open Marginal Finset

variable {n m : ℕ} {G : Graph n m} {x : QVector m} {Cf Cp : ℝ}

/-- The algorithmic parts of the face and prize theorems, specialized
to the rational data used in Section 1.3. -/
structure Components (G : Graph n m) (Cf Cp : ℝ) where
  face : QVector m → Label m
  prize : QVector m → QVector m → (Label m → Bool) → Label m
  face_spec (z : QVector m) : real z ∈ G.poly →
    face z ∈ G.faceBases (real z) ∧ G.Thin Cf (real z) (face z)
  prize_spec (z p : QVector m) : real z ∈ G.poly → (∀ i, 0 ≤ p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real z ∈ independencePoly B →
      ∀ test : Label m → Bool, (∀ T, test T = true ↔ T ∈ independentSets B) →
        let I := prize z p test
        I ∈ independentSets B ∧ cost (real p) (real z) ≤ 2 * cost (real p) (incidence I) ∧
          G.Thin Cp (real z) I

namespace Components
variable (A : Components G Cf Cp) (L : CutRoutine m)

def routines : Routines m where
  face := A.face
  independent z := (L.build n G z).1.test univ
  prize := A.prize

theorem correct (hn : 0 < n) : Correct G Cf Cp (A.routines L) :=
  ⟨A.face_spec,fun _ hz =>
    (L.build_spec n hn le_rfl hz).1.independence hn hz,A.prize_spec⟩

def oracle (lp : PrimalDual) (x : QVector m) :=
  round lp (A.routines L) (L.build n G x).1 x

theorem oracle_spec (lp : PrimalDual) (hn : 0 < n) (hK : 0 ≤ Cf + Cp) (hx : real x ∈ G.poly) :
    Rounds G (2*(Cf+Cp)) x (A.oracle L lp x) :=
  (A.correct L hn).oracle lp hK (L.build_spec n hn le_rfl hx).1 hx

theorem construction (lp : PrimalDual) (D : Ellipsoid) (basic : BasicLP) (hn : 0 < n)
    (hK : 0 ≤ Cf + Cp) (hx : real x ∈ G.poly) :
    let oracle := A.oracle L lp x
    let Z := compute D basic x oracle
    let T := collect D x oracle (limit D x)
    (L.build n G x).1.Models G (real x) ∧
    (∀ z, real z ∈ G.poly → (L.build n G z).2 ≤ CutRoutine.batches n * n^3) ∧
    Rounds G (2*(Cf+Cp)) x oracle ∧ T.length ≤ limit D x ∧
    (columns x T).card ≤ limit D x ∧
    (∀ U ∈ T, Encoded (bits x + 1) (normal x U) ∧
      ∃ c, Encoded (limit D x) c ∧ oracle c = U) ∧
    Basic x (columns x T) Z ∧ Z.support.card ≤ max 1 m ∧
    (∀ U ∈ Z.support, U ∈ G.trees ∧ incidence U ∈ G.face (real x) ∧
      G.Thin (2*(Cf+Cp)) (real x) U) ∧ RationalMarginals G (2*(Cf+Cp)) (real x) := by
  have ho := A.oracle_spec L lp hn hK hx
  refine ⟨(L.build_spec n hn le_rfl hx).1,fun z hz => (L.build_spec n hn le_rfl hz).2,ho,?_⟩
  have he : (m + bits x + 3)^D.exponent = limit D x := by unfold limit budget; congr 1
  have hh := compute_correct D basic ho
  rw [he] at hh
  exact hh

end Components
end ThinTrees.CostLP
