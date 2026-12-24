module

public import ThinTrees.RoundDriver
public import ThinTrees.FormTimePrices

@[expose] public section

/-! # Rational response matrices made from the selected pairs -/

noncomputable section
namespace ThinTrees.Refined
open Form Matrix Finset Marked.Instance
open scoped Classical

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Y : Mat n} {ε : ℝ} {w : P.Edge → ℝ}

abbrev QMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def liftMatrix (L : QMat n) := L.map (fun a => (a:ℝ))

def pairQ (a b : Vertex n) := vecMulVec (Form.Prices.coord a b) (Form.Prices.coord a b)
def triQ (a b c d : Vertex n) := pairQ a b - pairQ a c - pairQ b d

theorem tri_cast (a b c d : Vertex n) (i j : Fin n) :
    (triQ a b c d i j:ℝ) = tri a b c d i j := by
  simp [triQ,pairQ,Form.Prices.coord,Form.Prices.unit_eq,tri,pair,direction,vecMulVec]

def lapQ (T : Pack G x t) : QMat n := Frame.rationalS G (fun e => T.usage e)

theorem lap_cast (T : Pack G x t) : liftMatrix (lapQ T) = T.lap := by
  ext i j
  simp [lapQ,liftMatrix,Frame.rationalS,Pack.lap,Frame.S,Frame.form,
    Matrix.sum_apply,vecMulVec,Frame.cast_edge]

def demandQ (F : Class P Y ε w) (i j : F.I) :=
  let c := F.M.color i
  let L := F.geom.selection
  if i ∈ L.S c ∧ L.g c i = j then rationalFactor t (L.S c).card else 0

def chosenQ (F : Class P Y ε w) : QMat n :=
  ∑ i, ∑ j, demandQ F i j • triQ (F.M.x i) (F.M.x j) (F.M.y i) (F.M.y j)

theorem chosen_cast (F : Class P Y ε w) :
    let L := F.geom.selection
    liftMatrix (chosenQ F) = Z F.M (F.M.demand L.S L.g) := by
  intro L
  have he (i j : F.I) : (demandQ F i j : ℝ) = F.M.demand L.S L.g i j := by
    unfold demandQ demand
    dsimp only [L]
    split
    · rw [rationalFactor_eq,coefficient,F.k]
      rfl
    exact Rat.cast_zero
  ext i j
  simp only [chosenQ,liftMatrix,Z,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Rat.cast_sum,Rat.cast_mul,he,tri_cast,L]

def markedFactor : ℝ :=
  let K := Groups.packingConstant 100
  5 + 2*K + 2*(1+K)*(128*logConstant/3)

theorem markedFactor_nn : 0 ≤ markedFactor := by
  have hk := Groups.packingConstant_nn (by norm_num : (0:ℝ) ≤ 100)
  have hl : 0 < logConstant := by unfold logConstant; positivity
  unfold markedFactor
  positivity

/-- No existential coefficient matrix is used as the argument to the
maximum. The cyclic matching defines every summand of each candidate. -/
theorem chosen_spec (F : Class P Y ε w) (ht : F.Passed) (hw : ∀ e, 0 ≤ w e) (hε : 0 ≤ ε) :
    let L := liftMatrix (chosenQ F)
    Candidate P L ∧ F.cost ≤ markedFactor * (Hstar P w +
      (length T (dist Y ε) + (Y * L).trace) / (kappa t : ℝ)) := by
  obtain ⟨hp,hb⟩ := ht
  have hc : (0:ℝ) ≤ 100 := by norm_num
  obtain ⟨hz,hs⟩ := selected_estimate F.geom hp (Groups.packingConstant_nn hc)
    (Groups.ball_packing F.geom hc hb (makeCopies P F.M F.load F.length_eq))
  rw [chosen_cast]
  refine ⟨⟨F.Z_grid hz,Z_symm _ _,?_,?_⟩,?_⟩
  · intro s
    rw [Z_cut,← F.load]
    exact hz.cuts s
  · intro i j
    have hh := Z_entry F.M hz i j
    rw [F.k] at hh
    have hsize : (Fintype.card F.I : ℝ) ≤ 2 * Fintype.card P.Edge :=
      by exact_mod_cast marks_card P F.M F.marks
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hsize]) (Nat.cast_nonneg _))
  · rw [F.k,F.length_eq,F.metric] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ markedFactor_nn)
    refine add_le_add (W_bound P F.M hw F.radius) (div_le_div_of_nonneg_right
      (add_le_add le_rfl ?_) (Nat.cast_nonneg _))
    rw [← F.metric]
    exact Z_gain _ hz _ hε F.metric F.distinct

/-- Stable argmax in a specified list order. -/
def greatest {α : Type*} (w : α → ℚ) (seed : α) : List α → α
  | [] => seed
  | a :: l => let b := greatest w seed l
              if w a < w b then b else a

theorem greatest_spec {α : Type*} (w : α → ℚ) (seed : α) (l : List α) :
    (greatest w seed l = seed ∨ greatest w seed l ∈ l) ∧
    w seed ≤ w (greatest w seed l) ∧ ∀ a ∈ l, w a ≤ w (greatest w seed l) := by
  induction l with
  | nil => simp [greatest]
  | cons a l ih =>
    rw [greatest]
    dsimp only
    split
    · rename_i h
      exact ⟨ih.1.imp_right (List.mem_cons_of_mem _),ih.2.1,List.forall_mem_cons.mpr ⟨h.le,ih.2.2⟩⟩
    rename_i h
    have hh := le_of_not_gt h
    exact ⟨.inr List.mem_cons_self,ih.2.1.trans hh,
      List.forall_mem_cons.mpr ⟨le_rfl,fun i hi => (ih.2.2 i hi).trans hh⟩⟩

def totalQ (R : Panel P) : QMat n := ∑ k, R k

theorem total_cast (R : Panel P) : liftMatrix (totalQ R) = totalTest (asBlocks R) := by
  ext i j
  simp [totalQ,totalTest,liftMatrix,asBlocks,Matrix.sum_apply]

def gainQ (R : Panel P) (L : QMat n) := (totalQ R * L).trace

theorem gain_cast (R : Panel P) (L : QMat n) :
    (gainQ R L:ℝ) = (totalTest (asBlocks R) * liftMatrix L).trace := by
  rw [← total_cast]
  simp [gainQ,liftMatrix,Matrix.trace,Matrix.mul_apply]

end ThinTrees.Refined
