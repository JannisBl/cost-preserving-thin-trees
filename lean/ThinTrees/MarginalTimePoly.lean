module

public import ThinTrees.MarginalTimeReduction
public import ThinTrees.PrizeScales

@[expose] public section

/-! # Uniform polynomial majorants for Sections 1.3 and 1.4

Here f bounds the width returned by the rational primal-dual solver,
and q bounds the number of value queries of the external submodular
minimizer. Their arguments are the table length and the binary size of the rank minimization instance, respectively.
The polynomial bounds resource counts and lengths at the oracle level.
-/

namespace ThinTrees.CostLP
open Marginal Time

/-- The first term bounds all signed queries together. The others count
normal-coordinate visits and bound the basic table, the sparse output,
the signed table, solution widths and the scaled cut capacities. -/
def resources (n m b t Q : ℕ) (f : ℕ → ℕ) :=
  let d := tableBound n m b (t+1)
  t * queryUnits n m Q + t * (2*(t*m)) +
    basicTable m b t + resultBound m b + d + f d +
      capacityBits n m b + capacityBits n m (f d)

def masterLimit (k a : ℕ) := (a+a+3)^k

def envelope (k : ℕ) (q f : ℕ → ℕ) (a : ℕ) :=
  resources a a a (masterLimit k a) (q (PrizeAlgorithm.rankInput a)) f

private theorem table_poly {g : ℕ → ℕ} (h : Time.Poly g) :
    Time.Poly (fun a => tableBound a a a (g a + 1)) := by
  unfold tableBound Formulation.rowBound
  repeat' first | exact h | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

private theorem charge_poly {q : ℕ → ℕ} (hq : Time.Poly q) :
    Time.Poly (fun a => queryUnits a a (q a)) := by
  unfold queryUnits cutCount scanCount independentBound queryCount
  repeat' first | exact hq | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem envelope_poly {f q : ℕ → ℕ} (hf : Time.Poly f) (hq : Time.Poly q) (k : ℕ) :
    Time.Poly (envelope k q f) := by
  have ht : Time.Poly (masterLimit k) :=
    ((Time.Poly.id.add Time.Poly.id).add (.const 3)).pow k
  have hg : Time.Poly (fun a => q (PrizeAlgorithm.rankInput a)) :=
    hq.comp PrizeAlgorithm.rank_poly
  have h₁ := ht.mul (charge_poly hg)
  have h₂ := ht.mul ((Time.Poly.const 2).mul (ht.mul Time.Poly.id))
  have h₃ : Time.Poly (fun a => basicTable a a (masterLimit k a)) := by
    unfold basicTable
    repeat' first | exact ht | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul
  have h₄ : Time.Poly (fun a => resultBound a a) := by
    unfold resultBound Basic.weightBits Basic.gramBits Form.minorBits
    repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul
  have h₅ := table_poly ht
  have h₆ := hf.comp h₅
  have cap {u : ℕ → ℕ} (hu : Time.Poly u) : Time.Poly (fun a => capacityBits a a (u a)) := by
    unfold capacityBits
    repeat' first | exact hu | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul
  exact (((((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add (cap Time.Poly.id)).add (cap h₆))

theorem resources_le {f : ℕ → ℕ} (hf : Time.Poly f) {n m b t Q a u R : ℕ}
    (hn : n ≤ a) (hm : m ≤ a) (hb : b ≤ a) (ht : t ≤ u) (hQ : Q ≤ R) :
    resources n m b t Q f ≤ resources a a a u R f := by
  have hd : tableBound n m b (t+1) ≤ tableBound a a a (u+1) := by
    unfold tableBound Formulation.rowBound
    gcongr
  have hp := hf.mono hd
  have hc : queryUnits n m Q ≤ queryUnits a a R := by
    unfold queryUnits cutCount scanCount independentBound queryCount
    gcongr
  have hw : resultBound m b ≤ resultBound a a := by
    unfold resultBound Basic.weightBits Basic.gramBits Form.minorBits
    gcongr
  simp only [resources,basicTable,capacityBits]
  gcongr

theorem uniform_bound {f q : ℕ → ℕ} (hf : Time.Poly f) (hq : Time.Poly q) (D : Ellipsoid) :
    ∃ d : ℕ, ∀ (n m : ℕ) (x : QVector m),
      resources n m (Marginal.bits x) (limit D x) (q (PrizeAlgorithm.rankInput m)) f ≤ (n+m+Marginal.bits x+2)^d := by
  obtain ⟨d,hd⟩ := (envelope_poly hf hq D.exponent).power_bound
  refine ⟨d,fun n m x => le_trans ?_ (hd (n+m+Marginal.bits x))⟩
  unfold envelope
  refine resources_le hf (by omega) (by omega) (by omega) ?_ (hq.mono (PrizeAlgorithm.rank_poly.mono (by omega)))
  unfold limit budget masterLimit
  exact Nat.pow_le_pow_left (by omega) _

open PrizeAlgorithm MoveSearch

theorem rank_cap {m : ℕ} {o : Oracles m} {q : ℕ → ℕ} (hq : Time.Poly q) (ho : RankQueries o q) :
    ∀ k < 8*m, o.queries k ≤ q (rankInput m) := by
  intro k hk
  apply (ho k).trans
  apply hq.mono
  have he : (2*k*m).size ≤ 2*k*m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hh : k ≤ countLimit m := by
    unfold countLimit
    exact hk.le.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans (Nat.le_succ _))
  unfold rankInput
  exact Nat.add_le_add_right (Nat.add_le_add_left (he.trans (by gcongr)) _) _

def used {m n Λ₀ : ℕ} {G : Graph n m} {Cf : ℝ} (A : Half m Λ₀)
    (F : FaceRoutine G Cf) (L : CutRoutine m) (lp : PrimalDual)
    (D : Ellipsoid) (basic : BasicLP) (x : QVector m) (oracle : QVector m → Label m) :=
  let log := traced D x oracle (limit D x)
  (log.objectives.map (charges A F L lp x)).sum + log.coordinates +
    basicTable m (Marginal.bits x) (columns x log.trees).card + resultSize (compute D basic x oracle)

theorem Batch.resource_bound {m n Λ₀ Q : ℕ} {G : Graph n m} {Cf : ℝ} {A : Half m Λ₀}
    {F : FaceRoutine G Cf} {L : CutRoutine m} {lp : PrimalDual} {D : Ellipsoid}
    {basic : BasicLP} {x : QVector m} {oracle : QVector m → Label m} {f : ℕ → ℕ}
    (h : Batch A F L lp D basic x Q f oracle) :
    used A F L lp D basic x oracle ≤ resources n m (Marginal.bits x) (limit D x) Q f := by
  obtain ⟨he,_,_,_,_,hc⟩ := h.master.records
  have hr := h.master.finalLP.2
  have ho := h.master.output
  have ht := h.total
  simp only [used,resources,he]
  omega

/-- Uniform polynomial composition for the oracle-level reduction.
The submodular query bound is that of the external value-query solver.
The same oracle serves arbitrary signed objectives and the master run. -/
theorem polynomial_reduction {f q : ℕ → ℕ} {Cf : ℝ}
    (hls : SpannerInput) (hf : 0 < Cf) (hq : Time.Poly q)
    {lp : PrimalDual} (hlp : OutputBound lp f) (D : Ellipsoid) :
    ∃ d Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ {n m : ℕ} (G : Graph n m), 0 < n →
      ∀ (o : Oracles m), RankQueries o q → ∀ (F : FaceRoutine G Cf)
        (L : CutRoutine m) (basic : BasicLP) (x : QVector m), real x ∈ G.poly →
        ∃ (A : Half m Λ₀) (oracle : QVector m → Label m),
          A.queries = o.queries ∧ A.run = o.run ∧
          Batch A F L lp D basic x (q (rankInput m)) f oracle ∧
          used A F L lp D basic x oracle ≤ (n+m+Marginal.bits x+2)^d := by
  obtain ⟨d,hd⟩ := uniform_bound hlp.poly hq D
  obtain ⟨Λ,hΛ,ha⟩ := rational_batch hls hf
  refine ⟨d,Λ,hΛ,?_⟩
  intro n m G hn o ho F L basic x hx
  obtain ⟨A,oracle,hq',hr,h⟩ := ha G hn o F L lp hlp D basic x hx _ (rank_cap hq ho)
  exact ⟨A,oracle,hq',hr,h,h.resource_bound.trans (hd n m x)⟩

end ThinTrees.CostLP
