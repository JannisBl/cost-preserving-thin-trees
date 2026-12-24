module

public import ThinTrees.CostAugment

@[expose] public section

/-! # The rational reductions in Sections 1.3 and 1.4 -/

namespace ThinTrees.CostLP
open Marginal Finset
variable {n m : ℕ} {G : Graph n m} {x : QVector m}
  {P : Formulation m} {Cf Cp : ℝ}

/-- Deterministic algorithms used by the reduction, specialized to the
given graph. The prize routine is called only with η = 1/2, x = d = z,
and the independence oracle of the minimal face at z. -/
structure Routines (m : ℕ) where
  face : QVector m → Label m
  independent : QVector m → Label m → Bool
  prize : QVector m → QVector m → (Label m → Bool) → Label m

structure Correct (G : Graph n m) (Cf Cp : ℝ) (A : Routines m) : Prop where
  face (z : QVector m) : real z ∈ G.poly →
    A.face z ∈ G.faceBases (real z) ∧ G.Thin Cf (real z) (A.face z)
  independent (z : QVector m) : real z ∈ G.poly →
    ∀ T, A.independent z T = true ↔ T ∈ independentSets (G.faceBases (real z))
  prize (z p : QVector m) : real z ∈ G.poly → (∀ i, 0 ≤ p i) →
    ∀ B : Set (Label m), B.Nonempty → HasExchange B → real z ∈ independencePoly B →
      ∀ test : Label m → Bool, (∀ T, test T = true ↔ T ∈ independentSets B) →
        let I := A.prize z p test
        I ∈ independentSets B ∧ cost (real p) (real z) ≤ 2 * cost (real p) (incidence I) ∧
          G.Thin Cp (real z) I

def round (lp : PrimalDual) (A : Routines m) (P : Formulation m) (x c : QVector m) : Label m :=
  let zp := lp.solve P (cap x) c
  let test := A.independent zp.1
  let I := A.prize zp.1 zp.2 test
  augment test I (A.face zp.1)

variable {A : Routines m}

theorem Correct.answer (lp : PrimalDual) (h : Correct G Cf Cp A) (hK : 0 ≤ Cf + Cp)
    (hm : P.Models G (real x)) (hx : real x ∈ G.poly) (c : QVector m) :
    incidence (round lp A P x c) ∈ G.good (2*(Cf+Cp)) (real x) ∧
      cost (real c) (incidence (round lp A P x c)) ≤ cost (real c) (real x) := by
  let zp := lp.solve P (cap x) c
  have hs : Certificate P (cap x) c zp.1 zp.2 := certificate lp hm hx c
  have hz := ((hm.exact _).mp hs.primal).1
  obtain ⟨hT,ht⟩ := h.face _ hz
  have hi := h.independent _ hz
  obtain ⟨hI,hp,hthin⟩ := h.prize _ _ hz hs.sign (G.faceBases _) ⟨_,hT⟩
    (G.face_exchange _) (G.face_independent hz) _ hi
  obtain ⟨hu,hcost,hcut⟩ := augmented hi hT hI hs.nonnegative hp ht hthin
  exact cost_and_cuts hm hx hs hu hcost hK hcut

theorem Correct.oracle (lp : PrimalDual) (h : Correct G Cf Cp A) (hK : 0 ≤ Cf + Cp)
    (hm : P.Models G (real x)) (hx : real x ∈ G.poly) :
    Rounds G (2*(Cf+Cp)) x (round lp A P x) :=
  ⟨fun c => (h.answer lp hK hm hx c).1,fun c => (h.answer lp hK hm hx c).2⟩

/-- Choose the extended formulation once, outside the ellipsoid loop.
A single formulation and one pair of rounding routines answer all signed
queries. The final basic LP uses only the returned columns. -/
theorem Correct.reduction (lp : PrimalDual) (D : Ellipsoid) (basic : BasicLP)
    (h : Correct G Cf Cp A) (hK : 0 ≤ Cf + Cp) (hn : 0 < n) (hx : real x ∈ G.poly) :
    ∃ P : Formulation m, P.Models G (real x) ∧
      let oracle := round lp A P x
      let Z := compute D basic x oracle
      let L := collect D x oracle (limit D x)
      Rounds G (2*(Cf+Cp)) x oracle ∧ L.length ≤ limit D x ∧
      (columns x L).card ≤ limit D x ∧
      (∀ T ∈ L, Encoded (bits x + 1) (normal x T) ∧
        ∃ c, Encoded (limit D x) c ∧ oracle c = T) ∧
      Basic x (columns x L) Z ∧ Z.support.card ≤ max 1 m ∧
      (∀ T ∈ Z.support, T ∈ G.trees ∧ incidence T ∈ G.face (real x) ∧
        G.Thin (2*(Cf+Cp)) (real x) T) ∧ RationalMarginals G (2*(Cf+Cp)) (real x) := by
  obtain ⟨P,hm⟩ := model_exists hn hx
  have ho := h.oracle lp hK hm hx
  refine ⟨P,hm,ho,?_⟩
  have he : (m + bits x + 3)^D.exponent = limit D x := by unfold limit budget; congr 1
  have hh := compute_correct D basic ho
  rw [he] at hh
  exact hh

end ThinTrees.CostLP
