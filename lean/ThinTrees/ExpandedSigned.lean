module

public import ThinTrees.ExpandedWork

@[expose] public section

/-! # One signed objective of arbitrary encoding length

The two searches are traced at x and at the computed primal optimum.
Count the scans, cut answers and independence queries on the actual
path, dense visits to the two formulations, and the encoded input of
the primal-dual solve. Charge the nested prize and growth calls,
including the internal proposal work of both face computations.
-/

noncomputable section
namespace ThinTrees.CostLP
open Marginal PrizeAlgorithm FaceAlgorithm

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f p : ℕ → ℕ}
    {x c : QVector m} (A : Half m Λ₀) (F : FaceRoutine G Cf)
    (U : Procedures G Refined.width j) (W : ProposalCost G)
    (D : IntegerCut.Solver) (S : TableSolver f)

/-- The second product provides the independence oracle. Charging a
dense visit even for that product permits it to be stored explicitly. -/
def signedWork (q : ℕ → ℕ) (x c : QVector m) :=
  let R := execute A F D S.lp x c
  R.work + (R.first.visits + R.second.visits + R.first.table.length (cap x) c) +
    (ingredients D S G q j x c + signedExtra U W D S x c)

def signedInput (f : ℕ → ℕ) (a : ℕ) :=
  let w := f (tableBound a a a a)
  a+a+w+w+w+((1/2:ℚ).num.natAbs.size)+(1/2:ℚ).den.size+⌈(1/2:ℚ)⁻¹⌉₊+1

def signedLimit (f q j p : ℕ → ℕ) (a : ℕ) :=
  let b := signedInput f a
  quota a a (q (rankInput a)) + (cellBound a a + cellBound a a + tableBound a a a a) +
    (expandedIngredientBound q j p b + expandedFaceBound j p b)

theorem signedLimit_poly (hf : Time.Poly f) (hq : Time.Poly q) (hj : Time.Poly j)
    (hp : Time.Poly p) : Time.Poly (signedLimit f q j p) := by
  have hr := hq.comp rank_poly
  have hu : Time.Poly (fun a => queryUnits a a (q (rankInput a))) := by
    unfold queryUnits cutCount queryCount scanCount independentBound
    repeat' first | exact hr | exact Time.Poly.id | exact Time.Poly.const _ |
      apply Time.Poly.add | apply Time.Poly.mul
  have hc : Time.Poly (fun a => cellBound a a) := by
    unfold cellBound Formulation.rowBound
    repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
      apply Time.Poly.add | apply Time.Poly.mul
  have ht : Time.Poly (fun a => tableBound a a a a) := by
    unfold tableBound Formulation.rowBound
    repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
      apply Time.Poly.add | apply Time.Poly.mul
  have hw := hf.comp ht
  have hi : Time.Poly (signedInput f) :=
    .add (.add (.add (.add (.add (.add (.add (.add .id .id) hw) hw) hw) (.const _))
      (.const _)) (.const _)) (.const 1)
  exact .add (.add (hu.add ((Time.Poly.const 2).mul page_poly)) ((hc.add hc).add ht))
    (((expandedIngredient_poly hq hj hp).add (expandedFace_poly hj hp)).comp hi)

theorem signed_tables {N Q b : ℕ} {T : Label m}
    (h : Evaluated A F D S.lp x c N Q b T) :
    let R := execute A F D S.lp x c
    R.first.visits ≤ cellBound (n+1) m ∧ R.second.visits ≤ cellBound (n+1) m ∧
    R.first.table.length (cap x) c ≤ tableBound (n+1) m (Marginal.bits x) N := by
  have h₁ := h.signed.first
  obtain ⟨_,_,_,h₂,_⟩ := h.signed.solution
  simp only [execute,((IntegerCut.routine D m).traced h₁).product,
    ((IntegerCut.routine D m).traced h₂).product]
  exact ⟨h₁.visits,h₂.visits,(Formulation.length_le _ _ _).trans h.signed.input⟩

theorem signedWork_le (hq : Time.Poly q) (hj : Time.Poly j) (hp : Time.Poly p)
    (hw : W.Bounded p) {T : Label m}
    (h : Evaluated A F D S.lp x c (Marginal.bits c) (q (rankInput m))
      (f (tableBound (n+1) m (Marginal.bits x) (Marginal.bits c))) T) :
    signedWork A F U W D S q x c ≤
      signedLimit f q j p (n+1+m+Marginal.bits x+Marginal.bits c) := by
  let a := n+1+m+Marginal.bits x+Marginal.bits c
  have hn : n+1 ≤ a := by unfold a; omega
  have hm : m ≤ a := by unfold a; omega
  have hx : Marginal.bits x ≤ a := by unfold a; omega
  have hc : Marginal.bits c ≤ a := by unfold a; omega
  have ht : tableBound (n+1) m (Marginal.bits x) (Marginal.bits c) ≤ tableBound a a a a := by
    unfold tableBound Formulation.rowBound
    gcongr
  have hcell : cellBound (n+1) m ≤ cellBound a a := by
    unfold cellBound Formulation.rowBound
    gcongr
  have hwork : quota (n+1) m (q (rankInput m)) ≤ quota a a (q (rankInput a)) := by
    have hr := hq.mono (rank_poly.mono hm)
    unfold quota queryUnits cutCount queryCount scanCount independentBound
      CutRoutine.workBound Page.pageBound
    gcongr
  obtain ⟨h₁,h₂,h₃⟩ := signed_tables A F D S h
  refine Nat.add_le_add (Nat.add_le_add (h.trace.2.2.2.1.trans hwork)
    (Nat.add_le_add (Nat.add_le_add (h₁.trans hcell) (h₂.trans hcell)) (h₃.trans ht)))
    ((expanded_ingredients (q := q) U W D S hj hp hw x c).trans ?_)
  obtain ⟨_,hz,hv,_⟩ := h.signed.solution
  have hz' := hz.trans (S.poly.mono ht)
  have hv' := hv.trans (S.poly.mono ht)
  have hi : let L := IntegerCut.routine D m
            let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
            inputSize (n+1) zp.1 zp.1 zp.2 (1/2) ≤ signedInput f a := by
    simp only [inputSize,signedInput]
    gcongr
  exact Nat.add_le_add ((expandedIngredient_poly hq hj hp).mono hi)
    ((expandedFace_poly hj hp).mono hi)

/-- No restriction to the objectives seen by a column-generation run. -/
theorem uniform_evaluated_work (Cf : ℝ) (hq : Time.Poly q) (hj : Time.Poly j)
    (hp : Time.Poly p) :
    ∃ d : ℕ, ∀ {n m Λ₀ : ℕ} {G : Graph (n+1) m}
      (A : Half m Λ₀) (F : FaceRoutine G Cf) (U : Procedures G Refined.width j)
      (W : ProposalCost G), W.Bounded p →
      ∀ x c : QVector m, ∀ T, Evaluated A F D S.lp x c (Marginal.bits c) (q (rankInput m))
        (f (tableBound (n+1) m (Marginal.bits x) (Marginal.bits c))) T →
        signedWork A F U W D S q x c ≤ (n+1+m+Marginal.bits x+Marginal.bits c+2)^d := by
  obtain ⟨d,hd⟩ := (signedLimit_poly S.poly hq hj hp).power_bound
  exact ⟨d,fun A F U W hw _ _ _ h =>
    (signedWork_le A F U W D S hq hj hp hw h).trans (hd _)⟩

theorem uniform_signed_work (E : Ellipsoid) (basic : BasicLP) (Cf : ℝ)
    (hq : Time.Poly q) (hj : Time.Poly j) (hp : Time.Poly p) :
    ∃ d : ℕ, ∀ {n m Λ₀ : ℕ} {G : Graph (n+1) m}
      (A : Half m Λ₀) (F : FaceRoutine G Cf) (U : Procedures G Refined.width j)
      (W : ProposalCost G), W.Bounded p →
      ∀ x c : QVector m, Verified A F D S.lp E basic x q f →
        signedWork A F U W D S q x c ≤ (n+1+m+Marginal.bits x+Marginal.bits c+2)^d := by
  obtain ⟨d,hd⟩ := uniform_evaluated_work D S Cf hq hj hp
  exact ⟨d,fun A F U W hw x c h => hd A F U W hw x c _ (h.signed c)⟩

end ThinTrees.CostLP
