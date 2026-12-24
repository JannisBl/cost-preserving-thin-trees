module

public import ThinTrees.SigningTimeBlocks
public import ThinTrees.Repacking

@[expose] public section

/-! # Constructing the joint input from a rational auxiliary matrix

All zero padding, principal solves and radical factors are specified by
the supplied matrix and the quotient data. The analysis bounds the
pre-bisection bit lengths of both blocks.
-/

noncomputable section
namespace ThinTrees
open Matrix Finset Discrepancy Frame.Elimination

variable {n m t b k : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

theorem Pack.usage_bound (T : Pack G x t) (e : Fin m) : T.usage e ≤ t := by
  refine (sum_le_sum (s := univ) (g := fun _ : Fin t => 1)
    (fun i _ => show mark (T i).val e ≤ 1 by unfold mark; split <;> simp)).trans ?_
  simp

theorem Frame.representation_mono {r s : ℕ} (hn : n ≤ r) (hm : m ≤ s) (b : ℕ) :
    representationBits n m b ≤ representationBits r s b := by
  simp only [representationBits,dataBits,matrixBits,commonBits,weightBits,fuel,coeffBits,
    pivotBits,rowBits,Form.minorBits]
  gcongr

namespace Bundle
variable (Q : Bundle T b)

theorem edge_count : Fintype.card Q.Edge ≤ m*t := by
  have h := Q.subset (fun _ => 1) (by simp)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have hh : (Fintype.card Q.Edge : ℝ) ≤ ∑ _i : Fin m, (t:ℝ) :=
    h.trans (sum_le_sum fun i _ => Nat.cast_le.mpr (T.usage_bound i))
  simpa using (show Fintype.card Q.Edge ≤ ∑ _i : Fin m, t by exact_mod_cast hh)

theorem vertex_le (hb : 1 ≤ b) (i : Fin Q.q) : Q.nv i ≤ Q.ne i := by
  obtain ⟨f,hf⟩ := Q.packed i
  have hT := hf ⟨0,hb⟩
  have hh := card_le_univ (univ.filter fun e => f e = ⟨0,hb⟩)
  exact (Frame.connected_card _ hT.1).trans (hh.trans (Fintype.card_fin _).le)

theorem coord_count (hb : 1 ≤ b) : Fintype.card Q.Coord ≤ m*t := by
  apply le_trans _ Q.edge_count
  simp only [Coord,Edge,Fintype.card_sigma,Fintype.card_fin]
  exact sum_le_sum fun i _ => Q.vertex_le hb i

theorem quotient_le (i : Fin Q.q) : Q.ne i ≤ m*t := by
  have h := Fintype.card_le_of_injective _ (Q.tagged i).injective
  rw [Fintype.card_fin] at h
  exact h.trans Q.edge_count

def second (hb : 1 ≤ b) (e : Q.Edge) (i : Q.Coord) : Frame.Expr :=
  if h : i.1 = e.1 then Frame.expression (Q.packed e.1) hb e.2 (h ▸ i.2)
  else Frame.Expr.zero

theorem second_small (hb : 1 ≤ b) (e : Q.Edge) (i : Q.Coord) :
    (Q.second hb e i).small (Frame.representationBits (m*t) (m*t) b) := by
  unfold second
  split
  · rename_i h
    have hle := Frame.representation_mono ((Q.vertex_le hb e.1).trans (Q.quotient_le _))
      (Q.quotient_le e.1) b
    have hs := Frame.expression_bits (Q.packed e.1) hb e.2 (h ▸ i.2)
    exact ⟨hs.1.mono hle,hs.2.mono hle⟩
  exact Frame.Expr.zero_small _

theorem second_spec (hb : 1 ≤ b) :
    let u := exactVec (Q.second hb)
    (∀ y, ∑ e, (u e ⬝ᵥ y)^2 = y ⬝ᵥ y) ∧
      (∀ e, u e ⬝ᵥ u e ≤ Frame.threshold b) ∧
      ∀ i k (part : Fin (Q.nv i + 1) → Fin (k+1)), Function.Surjective part →
        Module.finrank ℝ (Submodule.span ℝ (u '' {e | e ∉ Q.between i part})) + k
          ≤ Fintype.card Q.Coord := by
  let v := fun i e j => (Frame.expression (Q.packed i) hb e j).value
  have he : exactVec (Q.second hb) = Q.extend v := by
    ext e i
    simp only [second,extend,inject,exactVec,v]
    split
    · rfl
    simp [Frame.Expr.zero,Frame.Expr.value]
  rw [he]
  have hf (i) := Frame.expression_frame (Q.packed i) hb
  refine ⟨?_,?_,Q.rank_outside v (fun i => (hf i).2.2)⟩
  · intro y
    rw [Fintype.sum_sigma]
    simp only [extend,dot_inject]
    have hv (i) : ∑ e, (v i e ⬝ᵥ Q.take i y)^2 = Q.take i y ⬝ᵥ Q.take i y :=
      Frame.eval_identity (hf i).1 _
    simp_rw [hv]
    rw [dotProduct,Fintype.sum_sigma]
    rfl
  · rintro ⟨i,e⟩
    simp only [extend,dot_inject,take_inject]
    exact (hf i).2.1 e

def augmented (T : Pack G x t) (L : Matrix (Fin n) (Fin n) ℚ) :=
  Frame.rationalS G (fun e => T.usage e) + L

theorem augmented_eq (T : Pack G x t) (L : Matrix (Fin n) (Fin n) ℚ) :
    castM (augmented T L) = T.lap + castM L := by
  have he : Frame.lift (fun e => (T.usage e:ℚ)) = fun e => (T.usage e:ℝ) := by
    ext i; simp [Frame.lift]
  unfold augmented
  rw [show T.lap = castM (Frame.rationalS G (fun e => T.usage e)) by
    rw [Frame.cast_S,he]; rfl]
  ext i j
  simp [castM,Matrix.map_apply]

def originalBits (n m t k : ℕ) := Frame.commonBits n (Frame.matrixBits n m t + k + 1)

variable {L : Matrix (Fin n) (Fin n) ℚ} {Q}

theorem augmented_height (T : Pack G x t) (hL : Form.Height k (castM L)) :
    Form.Height (originalBits n m t k) (castM (augmented T L)) := by
  have hs : ∀ e, Frame.Sized t (T.usage e:ℚ) :=
    fun e => (Frame.Sized.nat _).mono (T.usage_bound e)
  have hA := Frame.rationalS_size G hs
  exact Frame.height_of_entries fun i j =>
    (Frame.matrix_entry hA i j).add (Frame.matrix_entry hL i j)

theorem augmented_pos (h : Q.Controls (castM L)) (ht : 0 < t) :
    (castM (augmented T L)).PosDef := by
  rw [augmented_eq]
  exact (T.lap_pos ht).add_posSemidef h.psd

def first (h : Q.Controls (castM L)) (ht : 0 < t) (e : Q.Edge) (i : Fin n) : Frame.Expr :=
  let M := augmented T L
  ⟨Frame.Elimination.row M i ⬝ᵥ Frame.edge G ℚ (Q.label e),(pivot M i)⁻¹,by
    rw [Rat.cast_inv]
    exact inv_nonneg.mpr (by exact_mod_cast (pivot_pos M (pos _ (augmented_pos h ht)) i).le)⟩

theorem first_small (h : Q.Controls (castM L)) (ht : 0 < t)
    (hL : Form.Height k (castM L)) (e : Q.Edge) (i : Fin n) :
    (first h ht e i).small
      (Frame.coeffBits n (originalBits n m t k) + Frame.pivotBits n (originalBits n m t k)) := by
  have hp := augmented_pos h ht
  have hg := augmented_height T hL
  exact ⟨(Frame.dot_size hp hg G _ _).mono (Nat.le_add_right _ _),
    (Frame.pivot_size hp hg _).inv.mono (Nat.le_add_left _ _)⟩

theorem first_value (h : Q.Controls (castM L)) (ht : 0 < t) (e : Q.Edge) :
    exactVec (first h ht) e =
      Frame.whitening (augmented T L) *ᵥ Frame.edge G ℝ (Q.label e) := by
  let A := augmented T L
  ext i
  have hcast : ((Frame.Elimination.row A i ⬝ᵥ Frame.edge G ℚ (Q.label e) : ℚ) : ℝ) =
      (castM (factor A) *ᵥ Frame.edge G ℝ (Q.label e)) i := by
    simp only [castM,factor,mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul,
      Frame.cast_edge,Matrix.map_apply,of_apply]
  change ((Frame.Elimination.row A i ⬝ᵥ Frame.edge G ℚ (Q.label e) : ℚ) : ℝ) *
      Real.sqrt (((pivot A i)⁻¹ : ℚ):ℝ) = (Frame.whitening A *ᵥ _) i
  rw [Frame.whitening,← mulVec_mulVec,mulVec_diagonal,hcast,Rat.cast_inv,Real.sqrt_inv,mul_comm]

theorem first_spec (h : Q.Controls (castM L)) (ht : 0 < t) :
    let a := exactVec (first h ht)
    (∀ y, ∑ e, (a e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y) ∧
      (∀ e, a e ⬝ᵥ a e ≤ 2 * rate t ^ 2) ∧
      ∀ s, ∃ y, y ⬝ᵥ y ≤ 23 * T.load s ∧
        ∀ e, (a e ⬝ᵥ y)^2 = cutWeight G s (Q.label e) := by
  let W := Frame.whitening (augmented T L)
  have hid : W * (T.lap + castM L) * Wᵀ = 1 := by
    rw [← augmented_eq]
    exact (Frame.whitening_eq (pos _ (augmented_pos h ht))).1
  have hw : IsUnit W := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
    (show IsUnit (W * (T.lap + castM L) * Wᵀ) by rw [hid]; exact isUnit_one))
  have he : exactVec (first h ht) = fun e => W *ᵥ Frame.edge G ℝ (Q.label e) :=
    funext (first_value h ht)
  rw [he]
  let a := fun e => W *ᵥ Frame.edge G ℝ (Q.label e)
  have hadd (y : Fin n → ℝ) :
      (Wᵀ *ᵥ y) ⬝ᵥ T.lap *ᵥ Wᵀ *ᵥ y + (Wᵀ *ᵥ y) ⬝ᵥ (castM L) *ᵥ Wᵀ *ᵥ y = y ⬝ᵥ y := by
    have hh := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => y ⬝ᵥ N *ᵥ y) hid
    simp only [← mulVec_mulVec, one_mulVec] at hh
    rw [dotProduct_mulVec y W, ← mulVec_transpose] at hh
    simpa only [add_mulVec,dotProduct_add] using hh
  have hid' (y : Fin n → ℝ) (e : Q.Edge) :
      a e ⬝ᵥ y = Frame.edge G ℝ (Q.label e) ⬝ᵥ Wᵀ *ᵥ y := by
    rw [dotProduct_mulVec, vecMul_transpose]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    change ∑ e, (a e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y
    simp_rw [hid']
    rw [← hadd y, T.energy]
    refine (Q.subset (fun i => (Frame.edge G ℝ i ⬝ᵥ Wᵀ *ᵥ y)^2) (fun e => sq_nonneg _)).trans (le_add_of_nonneg_right ?_)
    simpa using h.psd.dotProduct_mulVec_nonneg (Wᵀ *ᵥ y)
  · intro e
    change a e ⬝ᵥ a e ≤ 2 * rate t ^ 2
    let z := Wᵀ *ᵥ a e
    have hown := (h.dominates e).dotProduct_mulVec_nonneg z
    rw [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,
        smul_eq_mul,edgeForm,outer_sq] at hown
    have hz : Frame.edge G ℝ (Q.label e) ⬝ᵥ z = a e ⬝ᵥ a e := (hid' _ _).symm
    rw [hz] at hown
    have hpos : 0 ≤ z ⬝ᵥ T.lap *ᵥ z :=
      by simpa using (T.lap_pos ht).posSemidef.dotProduct_mulVec_nonneg z
    have htotal : z ⬝ᵥ T.lap *ᵥ z + z ⬝ᵥ (castM L) *ᵥ z = a e ⬝ᵥ a e := hadd _
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    have hr : rate t ^ 2 = ((t:ℝ) ^ (1/12:ℝ))⁻¹ := by
      rw [rate,← Real.rpow_mul_natCast ht'.le, ← Real.rpow_neg ht'.le]
      norm_num
    rw [hr,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    by_cases hzero : a e ⬝ᵥ a e = 0
    · simp [hzero]
    have hp := lt_of_le_of_ne (Discrepancy.dot_nn (a e)) (Ne.symm hzero)
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hown,hpos,htotal]
  · intro s
    let y := (Wᵀ)⁻¹ *ᵥ ground s
    have hy : Wᵀ *ᵥ y = ground s := by
      unfold y
      rw [mulVec_mulVec, mul_nonsing_inv, one_mulVec]
      rw [det_transpose]
      exact (isUnit_iff_isUnit_det W).mp hw
    refine ⟨y,?_,?_⟩
    · rw [← hadd,hy,T.ground_load]
      linarith only [h.cuts s]
    · intro e
      rw [hid',hy,ground_sq]

end Bundle
end ThinTrees
