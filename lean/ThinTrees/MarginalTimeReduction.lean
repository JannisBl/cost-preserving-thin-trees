module

public import ThinTrees.MarginalTime

@[expose] public section

/-! # Composing the rational cost and marginal reductions

The resource count below is at the oracle level. Each cut call, each
primal-dual LP, each independence call and every graph scan during the
latter are counted. Table lengths and intermediate widths are separately
bounded in Signed and Master. The two uses of the face routine at a common
point z may share their answer.
-/

namespace ThinTrees.CostLP
open Marginal PrizeAlgorithm Finset MoveSearch

variable {n m Q N Λ₀ : ℕ} {G : Graph n m} {Cf : ℝ} {x c : QVector m}
  {f : ℕ → ℕ} (A : Half m Λ₀) (F : FaceRoutine G Cf) (L : CutRoutine m) (lp : PrimalDual)

/-- Count a build at x on every query even if the formulation is cached.
The constant three charges one signed LP and up to two face calls. -/
def charges (x c : QVector m) :=
  let P := L.build n G x
  let zp := lp.solve P.1 (cap x) c
  let J := L.build n G zp.1
  let R := plan A F zp.1 zp.2
  3 + P.2 + J.2 + R.cost (J.1.test univ) + inspect J.1 R

def queryUnits (n m Q : ℕ) :=
  3 + cutCount n + cutCount n + queryCount m Q + queryCount m Q * scanCount n m

theorem charged {b : ℕ} {T : Label m} (h : Signed A F L lp x c N Q b T) :
    charges A F L lp x c ≤ queryUnits n m Q := by
  obtain ⟨_,_,_,hz,_,hq,hi⟩ := h.solution
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h.first.calls _)
    hz.calls) hq) hi

structure Batch (D : Ellipsoid) (basic : BasicLP) (x : QVector m) (Q : ℕ)
    (f : ℕ → ℕ) (oracle : QVector m → Label m) : Prop where
  correct : Guarantee G (combined Cf Λ₀) x D basic oracle
  master : Master D basic x oracle
  every : ∀ c ∈ (traced D x oracle (limit D x)).objectives,
    Signed A F L lp x c (limit D x+1) Q (f (tableBound n m (Marginal.bits x) (limit D x+1)))
      (oracle c)
  total : ((traced D x oracle (limit D x)).objectives.map (charges A F L lp x)).sum ≤
    limit D x * queryUnits n m Q

theorem batch (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (hx : real x ∈ G.poly)
    (hQ : ∀ k < 8*m, A.queries k ≤ Q) (hlp : OutputBound lp f)
    (D : Ellipsoid) (basic : BasicLP) :
    Batch A F L lp D basic x Q f ((A.components F hn hf hΛ).oracle L lp x) := by
  let oracle := (A.components F hn hf hΛ).oracle L lp x
  let history := (traced D x oracle (limit D x)).objectives
  have h := A.guarantee F hn hf hΛ L lp D basic hx
  have hm := master h
  have hs (c) (hc : c ∈ history) :=
    signed A F L lp hn hf hΛ hx hQ hlp (hm.records.2.2.2.1 _ hc)
  refine ⟨h,hm,hs,?_⟩
  have steps (l : List (QVector m)) (hl : ∀ c ∈ l, c ∈ history) :
      (l.map (charges A F L lp x)).sum ≤ l.length * queryUnits n m Q := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)))
        (charged A F L lp (hs a (hl _ List.mem_cons_self)))
  exact (steps history (fun _ hc => hc)).trans (Nat.mul_le_mul_right _ hm.records.2.2.1)

/-- The uniform external value-query count for the submodular solver is
needed only at the polynomially bounded arguments 1 ≤ k < 8m. -/
theorem rational_batch (hls : SpannerInput) (hf : 0 < Cf) :
    ∃ Λ₀, 1 ≤ Λ₀ ∧ ∀ {n m : ℕ} (G : Graph n m) (_hn : 0 < n)
      (o : Oracles m) (F : FaceRoutine G Cf) (L : CutRoutine m)
      (lp : PrimalDual) {f : ℕ → ℕ}, OutputBound lp f →
      ∀ (D : Ellipsoid) (basic : BasicLP) (x : QVector m), real x ∈ G.poly →
      ∀ Q, (∀ k < 8*m, o.queries k ≤ Q) →
        ∃ (A : Half m Λ₀) (oracle : QVector m → Label m),
          A.queries = o.queries ∧ A.run = o.run ∧ Batch A F L lp D basic x Q f oracle := by
  obtain ⟨Λ,hΛ,hA⟩ := half_exact hls
  refine ⟨Λ,hΛ,?_⟩
  intro n m G hn o F L lp f hlp D basic x hx Q hQ
  obtain ⟨A,hq,hr⟩ := hA m o
  exact ⟨A,_,hq,hr,batch A F L lp hn hf hΛ hx (by rw [hq]; exact hQ) hlp D basic⟩

end ThinTrees.CostLP
