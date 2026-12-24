module

public import ThinTrees.ControllerTime
public import ThinTrees.ProductPrepareTime
public import ThinTrees.SigningTimeMembership

@[expose] public section

/-! # Summing the ingredient budgets over the adaptive list of signed costs -/

noncomputable section
namespace ThinTrees.CostLP
open Marginal PrizeAlgorithm FaceAlgorithm

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f : ℕ → ℕ}
  {x c : QVector m} {o : Oracles m} (A : Half m Λ₀) (F : FaceRoutine G Cf)
  (U : Procedures G Refined.width j) (D : IntegerCut.Solver) (S : TableSolver f)
  (E : Ellipsoid) (basic : BasicLP)

/-- Allow the face call in the growth plan to repeat the computation
already performed in the prize plan. The two calls have identical inputs. -/
def ingredients (G : Graph (n+1) m) (q j : ℕ → ℕ) (x c : QVector m) :=
  let L := IntegerCut.routine D m
  let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
  let a := inputSize (n+1) zp.1 zp.1 zp.2 (1/2)
  ingredientBound q j a + faceBound Refined.width j a

def masterWork (q j : ℕ → ℕ) (x : QVector m) :=
  let costs := (traced E x (controller A F D S.lp x) (limit E x)).objectives
  totalWork A F D S.lp E basic x + visitCount A F D S E x +
    (costs.map (ingredients D S G q j x)).sum

def aggregateLimit (f : ℕ → ℕ) (k a : ℕ) :=
  let w := f (tableBound a a a (masterLimit k a + 1))
  a+a+w+w+w+((1/2:ℚ).num.natAbs.size)+(1/2:ℚ).den.size+⌈(1/2:ℚ)⁻¹⌉₊+1

def aggregateBound (f q j : ℕ → ℕ) (k a : ℕ) :=
  let b := aggregateLimit f k a
  masterLimit k a * (ingredientBound q j b + faceBound Refined.width j b)

theorem aggregate_poly (hf : Time.Poly f) (hq : Time.Poly q) (hj : Time.Poly j) (k : ℕ) :
    Time.Poly (aggregateBound f q j k) := by
  have h : Time.Poly (masterLimit k) :=
    ((Time.Poly.id.add .id).add (.const 3)).pow k
  have ht : Time.Poly (fun a => tableBound a a a (masterLimit k a+1)) := by
    unfold tableBound Formulation.rowBound
    repeat' first | exact h | exact Time.Poly.id | exact Time.Poly.const _ |
      apply Time.Poly.add | apply Time.Poly.mul
  have hw := hf.comp ht
  have ha : Time.Poly (aggregateLimit f k) :=
    .add (.add (.add (.add (.add (.add (.add (.add .id .id) hw) hw) hw) (.const _))
      (.const _)) (.const _)) (.const 1)
  exact h.mul (((ingredient_poly hq hj).add (faceBound_poly Refined.width_poly hj)).comp ha)

theorem aggregate_le (hq : Time.Poly q) (hj : Time.Poly j)
    (h : Verified A F D S.lp E basic x q f) :
    let costs := (traced E x (controller A F D S.lp x) (limit E x)).objectives
    (costs.map (ingredients D S G q j x)).sum ≤
      aggregateBound f q j E.exponent (n+1+m+Marginal.bits x) := by
  intro costs
  let a := n+1+m+Marginal.bits x
  let b := aggregateLimit f E.exponent a
  have hn : n+1 ≤ a := by unfold a; omega
  have hm : m ≤ a := by unfold a; omega
  have hx : Marginal.bits x ≤ a := by unfold a; omega
  have ht : limit E x ≤ masterLimit E.exponent a := by
    unfold limit budget masterLimit
    exact Nat.pow_le_pow_left (by omega) _
  have htable : tableBound (n+1) m (Marginal.bits x) (limit E x+1) ≤
      tableBound a a a (masterLimit E.exponent a+1) := by
    unfold tableBound Formulation.rowBound
    gcongr
  refine le_trans (List.sum_le_length_nsmul _
    (ingredientBound q j b + faceBound Refined.width j b) ?_) ?_
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,hz,hp,_⟩ := (h.result.every c hc).solution
    have hz' := hz.trans (S.poly.mono htable)
    have hp' := hp.trans (S.poly.mono htable)
    have hle : let L := IntegerCut.routine D m
               let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
               inputSize (n+1) zp.1 zp.1 zp.2 (1/2) ≤ b := by
      simp only [inputSize,b,aggregateLimit]
      gcongr
    exact Nat.add_le_add ((ingredient_poly hq hj).mono hle)
      ((faceBound_poly Refined.width_poly hj).mono hle)
  rw [List.length_map,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h.result.master.records.2.2.1.trans ht)

set_option maxHeartbeats 800000 in
theorem uniform_work (Cf : ℝ) (hq : Time.Poly q) (hj : Time.Poly j) :
    ∃ d : ℕ, ∀ {n m Λ₀ : ℕ} {G : Graph (n+1) m}
      (A : Half m Λ₀) (F : FaceRoutine G Cf) (x : QVector m), real x ∈ G.poly →
      Verified A F D S.lp E basic x q f →
      masterWork A F D S E basic q j x ≤ (n+1+m+Marginal.bits x+2)^d := by
  obtain ⟨d,hd⟩ := TableSolver.total (Cf := Cf) D S E basic hq
  obtain ⟨k,hk⟩ := ((((Time.Poly.id.add (.const 2)).pow d).add
    (aggregate_poly S.poly hq hj E.exponent))).power_bound
  refine ⟨k,?_⟩
  intro n m Λ₀ G A F x hx h
  exact (Nat.add_le_add (hd A F x (by omega) hx h) (aggregate_le A F D S E basic hq hj h)).trans
    (hk (n+1+m+Marginal.bits x))

end ThinTrees.CostLP
