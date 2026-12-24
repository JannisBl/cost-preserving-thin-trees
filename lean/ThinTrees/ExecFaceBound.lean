module

public import ThinTrees.ExecFaceSelection
public import ThinTrees.CheckedResponse

@[expose] public section

/-! # The marked estimate for an explicitly enumerated selection

The ball and pair tests apply to the very same pairs whose weighted
triangle forms enter the candidate matrix.
-/

noncomputable section
namespace ThinTrees.Runtime.Centers
open Form Refined Marked.Instance Matrix Finset
section
variable {I F V : Type} [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
    {M : Marked.Instance I F V}

theorem estimate (h : M.Geometry) (L : Selection M) (ht : L.Passes)
    {K : ℝ} (hk : 0 ≤ K) (hpack : ∀ G : Groups M,
      ∑ i ∈ G.keep, M.r i ≤ K * (M.D / M.κ + G.charges)) :
    let z := M.demand L.S L.g
    M.Certificate z ∧
      ∑ i, M.r i ≤ (5 + 2*K + 2*(1+K)*(128*logConstant/3)) *
        (M.W + (M.D + M.form z M.d) / M.κ) := by
  let G := L.groups
  let z := M.demand L.S L.g
  obtain ⟨hc,hg⟩ := L.selected_certificate h ht
  refine ⟨hc, ?_⟩
  have hW : 0 ≤ M.W := Finset.sum_nonneg fun f _ => h.maximum_nn f
  have hd := div_nonneg h.D_nonneg h.κ_pos.le
  have hz := div_nonneg hc.gain h.κ_pos.le
  have hl : 0 ≤ 128 * logConstant / 3 := by unfold logConstant; positivity
  have hmul : 0 ≤ 2 * (1+K) * (128 * logConstant / 3) := by positivity
  rw [add_div]
  have hsmall : ∑ i, M.r i ≤ 5 * M.W + 2*K * (M.D / M.κ) +
      2*(1+K)*(128*logConstant/3) * (M.form z M.d / M.κ) := by
    linarith only [G.reduction h, hpack G,
      mul_le_mul_of_nonneg_left (G.charge_bound h hg) (show 0 ≤ 1+K by positivity)]
  refine hsmall.trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add (by gcongr; linarith) (by gcongr; linarith))
    (by gcongr; linarith)

end

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Y : Mat n} {ε : ℝ} {w : P.Edge → ℝ}
section
variable {I F : Type} [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
    {M : Marked.Instance I F (Vertex n)} (L : Selection M)

def weighted (t : ℕ) (L : Selection M) : QMat n :=
  ∑ f, ∑ i ∈ L.S f, rationalFactor t (L.S f).card •
    triQ (M.x i) (M.x (L.g f i)) (M.y i) (M.y (L.g f i))

theorem weighted_cast (hk : M.κ = (kappa t : ℝ)) :
    liftMatrix (weighted t L) = Z M (M.demand L.S L.g) := by
  ext a b
  simp only [weighted,liftMatrix,Z,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Rat.cast_sum,Rat.cast_mul,rationalFactor_eq,tri_cast]
  rw [← Finset.sum_fiberwise Finset.univ M.color]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hs : L.S f ⊆ Finset.univ.filter (fun i => M.color i = f) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.color f i hi).1⟩
  rw [← Finset.sum_subset hs (f := fun i => ∑ j, M.demand L.S L.g i j *
    tri (M.x i) (M.x j) (M.y i) (M.y j) a b)
    (by intro i hi hnot; simp [Marked.Instance.demand,(Finset.mem_filter.mp hi).2,hnot])]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Marked.Instance.demand,(L.color f i hi).1,hi,coefficient,hk]
  exact .inl rfl

end

/-- The conclusion of the marked estimate for the computed pairs. -/
def Certified {I F V : Type} [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
    {M : Marked.Instance I F V} (L : Selection M) : Prop :=
  let z := M.demand L.S L.g
  M.Certificate z ∧ ∑ i, M.r i ≤ markedFactor * (M.W + (M.D + M.form z M.d) / M.κ)

theorem weighted_spec (F : Class P Y ε w) [DecidableEq F.I] (L : Selection F.M)
    (ht : Certified L) (hw : ∀ e, 0 ≤ w e) (hε : 0 ≤ ε) :
    let X := liftMatrix (weighted t L)
    Candidate P X ∧ F.cost ≤ markedFactor * (Hstar P w +
      (length T (dist Y ε) + (Y * X).trace) / (kappa t : ℝ)) := by
  obtain ⟨hz,hs⟩ := ht
  rw [weighted_cast L F.k]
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

end ThinTrees.Runtime.Centers
