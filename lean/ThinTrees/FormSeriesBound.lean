module

public import ThinTrees.FormSeries
public import ThinTrees.FormExecution

@[expose] public section

/-! # Rational work for a Taylor query anywhere in an adaptive run -/

noncomputable section
namespace ThinTrees.Refined
open Matrix Form Form.Taylor Optimization

def perQuery (z : ℕ) := seriesCost (dim z) (degree z) (testBits z)

theorem perQuery_poly : Time.Poly perQuery := by
  have hm : Time.Poly (fun z => multiplyCost (dim z) (testBits z) (degree z)) :=
    .add (.add (.add (.const 1) (.mul dim_poly
      (.add (.add (.add (testBits_poly.add (.const 1)) (testBits_poly.add (.const 1)))
        (.const 1)) (.const 1)))) (degree_poly.add (.const 1))) (.const 1)
  have hs : Time.Poly (fun z => sumCost (degree z) (testBits z)) :=
    .add (.const 1) (.mul degree_poly (.add (testBits_poly.add (.const 1)) (.const 1)))
  have hd : Time.Poly (fun z => divideCost (dim z) (degree z) (testBits z)) :=
    .add (.add hs (.add (.const 1) (.mul dim_poly (hs.add (.const 1))))) (.const 1)
  exact .add (.mul (.mul degree_poly (dim_poly.mul dim_poly)) (.add (.const 2) hm))
    (.mul (dim_poly.mul dim_poly) hd)

variable {n m t z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

set_option maxHeartbeats 800000 in
theorem evaluate_prefix (P : Pool T) {a j : ℕ} (hn : 0 < n) (hn' : n ≤ z) (ht : t ≤ z)
    (hj : j ≤ rounds P) {L : ℕ → Mat n} {p : ℕ → P.Edge → ℝ}
    (h : ∀ i < j, Valid (record P) (gamma t) (allowance t) (budget T) P.group
      ground T.load (L i) (p i))
    (hs : Sufficient (margin n/budget T/4 * rounds P) (margin n/budget T) a)
    (hmin : ∀ u, Sufficient (margin n/budget T/4 * rounds P) (margin n/budget T) u → a ≤ u) :
    let X := queryMatrix P a j L p
    let r := Fintype.card (Fin n × Option P.Edge)
    let c := bits (scale n t + (2*Fintype.card P.Edge)^2) r a
    ∃ W : Matrix (Fin n × Option P.Edge) (Fin n × Option P.Edge) ℚ,
      Represents (reduced W a) (X.trace⁻¹ • X) ∧
      (∀ k, k+1 < a → ∀ i l, Work (inStep W k) (multiplyCost r c a) (term W (k+1) i l)) ∧
      (∀ i l, Work (inTable W a) (divideCost r a c) (reduced W a i l)) ∧
      seriesCost r a c ≤ perQuery z := by
  intro X r c
  let M := fun i => response (record P) (gamma t) (L i) (p i)
  let H := state M (margin n/budget T/4) (budget T) j
  let s := margin n/budget T/4 * rounds P
  let D := denominator (Fintype.card P.Edge)
  have hD := denominator_pos (Fintype.card P.Edge)
  have hm (i) (hi : i < j) : (M i).IsHermitian :=
    response_hermitian (record_psd P) (h i hi).symmetric _ _
  have hh : H.IsHermitian := by
    unfold H state
    apply Matrix.IsHermitian.smul _ (star_trivial _)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hm i (Finset.mem_range.mp hi)).eq
  have hb := budget_pos T
  have hr : InRange H s :=
    state_range (by unfold margin; positivity) hj hm (fun i hi => (h i hi).norm_bound)
  obtain ⟨h₁,h₂⟩ := scale_clears T (rounds P)
  have hm' : Form.OnGrid D (∑ i ∈ Finset.range j, M i) :=
    Form.OnGrid.sum (fun i hi => (h i (Finset.mem_range.mp hi)).grid_response
      (fun e => pair_integral (G.src (P.label e)) (G.dst (P.label e))) (Form.Clears.nat _ _))
  have hg : Form.OnGrid (scale n t*D) (H + s • (1 : Big (Fin n) P.Edge)) :=
    Form.OnGrid.add (fun i j => h₁.mul (hm' i j))
      ((Form.OnGrid.one 1).smul (h₂.enlarge (dvd_mul_right _ _)))
  have hd : 0 < scale n t*D := Nat.mul_pos (by unfold scale; positivity) hD
  have hu : scale n t*D ≤ 2^(scale n t+(2*Fintype.card P.Edge)^2) := by
    rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (denominator_bound _)
  choose W hw using hg.rational hd
  have hw' : Represents (Matrix.of W) (H + s • (1 : Big (Fin n) P.Edge)) := fun i l =>
    (hw i l).symm
  refine ⟨Matrix.of W,reduced_spec hw' a,
    fun k hk => term_work hw' hh hr hs hg hd hu hk,reduced_work hw' hh hr hs hg hd hu,?_⟩
  obtain ⟨ha,hr',_⟩ := query_size P hn hn' ht hj h hs hmin
  have he := P.edge_count.trans (Nat.mul_le_mul ht hn')
  have hc : c ≤ testBits z := by
    unfold c testBits bits scale
    gcongr
  unfold perQuery seriesCost divideCost sumCost multiplyCost
  gcongr

def matrixBudget (z : ℕ) := (z+1)*roundLimit z z * perQuery z + loopCount z

theorem matrix_poly : Time.Poly matrixBudget :=
  .add (.mul (.mul (.add .id (.const 1)) round_poly) perQuery_poly) loop_poly

theorem Execution.matrix_bound {k u : ℕ} {A B : Refined T} {C : ℝ} (h : Execution C A B k u)
    (hn : n ≤ z) (ht : t ≤ z) : u*perQuery z + u*testCount z ≤ matrixBudget z :=
  have hb := h.bounds hn ht
  Nat.add_le_add (Nat.mul_le_mul_right _ hb.2.1) hb.2.2

end ThinTrees.Refined
