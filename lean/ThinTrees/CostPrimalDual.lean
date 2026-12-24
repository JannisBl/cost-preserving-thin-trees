module

public import ThinTrees.CostProduct

@[expose] public section

/-! # The rational primal and dual for Section 1.3

Use the extended formulation of the face product. The only additional
inequalities are the m coordinate bounds. The returned dual certificate
uses their prices. Its single lower bound comes from weak duality for
the remaining rows, with the primal and dual optimal values equal.
-/

namespace ThinTrees.CostLP
open Marginal Finset
variable {n m : ℕ} {G : Graph n m} {x b c z p : QVector m} {P : Formulation m}

/-- Partial dualization of the coordinate upper bounds. -/
structure Certificate (P : Formulation m) (b c z p : QVector m) : Prop where
  primal : P.projects (real z)
  cap : ∀ i, z i ≤ b i
  sign : ∀ i, 0 ≤ p i
  dual : ∀ y, P.projects y →
    cost (real c) (real z) ≤ cost (real c) y + cost (real p) y - cost (real p) (real b)

/-- Standard rational LP solver for the explicit product system plus
upper bounds. The instance supplies the finite graph and mask data,
bound vector and objective. It does not supply a separation oracle
for the face, the tree family, or any of the cut constraints. -/
structure PrimalDual where
  solve {m : ℕ} (P : Formulation m) (b c : QVector m) : QVector m × QVector m
  correct {m : ℕ} (P : Formulation m) (b c : QVector m) :
    IsCompact {y | P.projects y} →
    (∃ y, P.projects y ∧ ∀ i, y i ≤ real b i) →
    Certificate P b c (solve P b c).1 (solve P b c).2

theorem Certificate.nonnegative (h : Certificate P b c z p) (i : Fin m) :
    0 ≤ real p i := by change 0 ≤ (p i : ℝ); exact_mod_cast h.sign i

theorem Certificate.complementary (h : Certificate P b c z p) :
    cost (real p) (real z) = cost (real p) (real b) := by
  refine le_antisymm (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.nonnegative i)) ?_
  · change (z i : ℝ) ≤ b i
    exact_mod_cast h.cap i
  · linarith only [h.dual _ h.primal]

theorem Certificate.minimum (h : Certificate P b c z p) (y : EdgeVec m) (hy : P.projects y) :
    cost (real c) (real z) + cost (real p) (real z) ≤ cost (real c) y + cost (real p) y := by
  linarith only [h.dual _ hy,h.complementary]

def cap (x : QVector m) : QVector m := fun i => 2 * x i

theorem cap_real (x : QVector m) (i : Fin m) : real (cap x) i = 2 * real x i := by
  simp [real,cap]

theorem certificate (lp : PrimalDual) (hm : P.Models G (real x))
    (hx : real x ∈ G.poly) (c : QVector m) :
    Certificate P (cap x) c (lp.solve P (cap x) c).1 (lp.solve P (cap x) c).2 := by
  have he : {y | P.projects y} = G.face (real x) := Set.ext hm.exact
  apply lp.correct
  · rw [he]; exact G.face_compact _
  refine ⟨real x,hm.all _ (G.mem_face hx),fun i => ?_⟩
  rw [cap_real]
  linarith only [G.nonneg hx i]

theorem cost_and_cuts (hm : P.Models G (real x)) (hx : real x ∈ G.poly)
    (h : Certificate P (cap x) c z p) {U : Label m} (hu : U ∈ G.faceBases (real z))
    (hp : cost (real p) (real z) ≤ 2 * cost (real p) (incidence U))
    {K : ℝ} (hK : 0 ≤ K) (hc : G.Thin K (real z) U) :
    incidence U ∈ G.good (2*K) (real x) ∧
      cost (real c) (incidence U) ≤ cost (real c) (real x) := by
  have hz := (hm.exact _).mp h.primal
  refine ⟨⟨U,hu.1,rfl,G.face_mono hz hu.2,?_⟩,?_⟩
  · intro s hs
    have he : ∑ i ∈ G.cut s, real z i ≤ 2 * ∑ i ∈ G.cut s, real x i := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← cap_real]
      change (z i : ℝ) ≤ (cap x i : ℝ)
      exact_mod_cast h.cap i
    exact (hc s hs).trans ((mul_le_mul_of_nonneg_left he hK).trans (by ring_nf; exact le_rfl))
  · let l := costMap (real c) + costMap (real p)
    have hmin : ∀ v ∈ G.face (real x), l (real z) ≤ l v :=
      fun v hv => h.minimum v (hm.all _ hv)
    have heq : l (incidence U) = l (real z) :=
      (hu.2.2 _ ((G.face_spec _).minimizers l _ hmin) ⟨hz,rfl⟩).2
    have hcx := hmin _ (G.mem_face hx)
    have he : cost (real p) (real z) = 2 * cost (real p) (real x) := by
      rw [h.complementary,cost,cost,Finset.mul_sum]
      exact sum_congr rfl fun i _ => by rw [cap_real]; ring
    simp only [l,LinearMap.add_apply,costMap_apply] at heq hcx
    linarith only [hp,heq,hcx,he]

end ThinTrees.CostLP
