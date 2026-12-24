module

public import ThinTrees.Quotients
public import ThinTrees.Discrepancy
public import ThinTrees.RationalBlock

@[expose] public section

/-! # Whitening the original block in Section 2.2

All quantities refer to the same original packing T, even if Q has been
refined several times. The cuts in the first block use the original endpoints.
-/

noncomputable section
namespace ThinTrees
open Matrix Finset
open scoped MatrixOrder

variable {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def ground (s : Fin (n+1) → Bool) (i : Fin n) : ℝ := if s i.succ ≠ s 0 then 1 else 0

def edgeForm (G : Graph (n+1) m) (e : Fin m) :=
  vecMulVec (Frame.edge G ℝ e) (Frame.edge G ℝ e)

def Pack.lap (T : Pack G x t) := Frame.S G (fun e => T.usage e)

theorem ground_sq (G : Graph (n+1) m) (s : Fin (n+1) → Bool) (e : Fin m) :
    (Frame.edge G ℝ e ⬝ᵥ ground s)^2 = Bundle.cutWeight G s e := by
  have hg (a : Fin (n+1)) :
      Fin.cons (α := fun _ => ℝ) 0 (ground s) a = if s a ≠ s 0 then 1 else 0 := by
    cases a using Fin.cases <;> simp [ground]
  rw [Frame.edge_dot,hg,hg]
  simp only [Bundle.cutWeight,incidence, Graph.cut, mem_filter, mem_univ, true_and]
  cases s (G.src e) <;> cases s (G.dst e) <;> cases s 0 <;> norm_num

theorem outer_sq (a z : Fin n → ℝ) : z ⬝ᵥ vecMulVec a a *ᵥ z = (a ⬝ᵥ z)^2 := by
  rw [vecMulVec_mulVec]
  simp [dotProduct, Finset.mul_sum, sq, mul_comm, mul_left_comm]

theorem Pack.lap_pos (T : Pack G x t) (ht : 0 < t) : T.lap.PosDef := by
  classical
  have hp : T.lap.PosSemidef := by
    rw [← nonneg_iff_posSemidef]
    unfold lap Frame.S Frame.form
    apply Finset.sum_nonneg
    intro e _
    have h : (edgeForm G e).PosSemidef := by
      simpa [edgeForm] using posSemidef_vecMulVec_self_star (Frame.edge G ℝ e)
    exact (h.smul (Nat.cast_nonneg _)).nonneg
  apply hp.posDef_iff_det_ne_zero.mpr
  unfold lap Frame.S
  rw [Frame.det_tree_sum]
  let i : Fin t := ⟨0,ht⟩
  apply ne_of_gt
  apply Finset.sum_pos' (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  refine ⟨(T i).val,mem_filter.mpr ⟨mem_univ _,(T i).property.1⟩, Finset.prod_pos ?_⟩
  intro e he
  have hs : mark (T i).val e ≤ T.usage e := Finset.single_le_sum (f := fun j => mark (T j).val e)
    (fun j _ => Nat.zero_le _) (mem_univ i)
  simpa [mark,he] using (show 0 < (T.usage e : ℝ) from
    Nat.cast_pos.mpr (lt_of_lt_of_le (by simp [mark,he]) hs))

theorem Pack.energy (T : Pack G x t) (z : Fin n → ℝ) :
    z ⬝ᵥ T.lap *ᵥ z = ∑ e, (T.usage e : ℝ) * (Frame.edge G ℝ e ⬝ᵥ z)^2 := by
  simp only [lap,Frame.S,Frame.form,sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,
    smul_eq_mul,outer_sq]

theorem Pack.ground_load (T : Pack G x t) (s : Fin (n+1) → Bool) :
    ground s ⬝ᵥ T.lap *ᵥ ground s = T.load s := by
  simp [energy,ground_sq,Bundle.cutWeight,incidence,load]

namespace Bundle
variable (Q : Bundle T b) (L : Matrix (Fin n) (Fin n) ℝ)

/-- The two form inequalities used for signing, restricted to A₁. -/
structure Controls : Prop where
  psd : L.PosSemidef
  cuts (s : Fin (n+1) → Bool) : ground s ⬝ᵥ L *ᵥ ground s ≤ 22 * T.load s
  dominates (e : Q.Edge) :
    (L - ((t : ℝ)^(1/12 : ℝ) / 2) • edgeForm G (Q.label e)).PosSemidef

variable {Q L}

theorem Controls.whitened (h : Q.Controls L) (hrat : IsRationalMatrix L) (ht : 0 < t) :
    ∃ a : Q.Edge → Fin n → ℝ,
      (∀ e i, Frame.Radical (a e i)) ∧
      (∀ y, ∑ e, (a e ⬝ᵥ y)^2 ≤ y ⬝ᵥ y) ∧
      (∀ e, a e ⬝ᵥ a e ≤ 2 * rate t ^ 2) ∧
      ∀ s, ∃ y, y ⬝ᵥ y ≤ 23 * T.load s ∧
        ∀ e, (a e ⬝ᵥ y)^2 = cutWeight G s (Q.label e) := by
  let M := T.lap + L
  let w : Frame.Weights m := fun e => T.usage e
  have hlap : IsRationalMatrix T.lap := by
    have he : T.lap = Frame.Elimination.castM (Frame.rationalS G w) := by
      rw [Frame.cast_S]
      have he : Frame.lift w = fun e => (T.usage e : ℝ) := by ext; simp [Frame.lift, w]
      rw [he]
      rfl
    rw [he]
    exact fun i j => ⟨Frame.rationalS G w i j,rfl⟩
  obtain ⟨W,hw,hid,hrad⟩ := Frame.rational_block G
    ((T.lap_pos ht).add_posSemidef h.psd) (hlap.add hrat)
  let a := fun e => W *ᵥ Frame.edge G ℝ (Q.label e)
  have hadd (y : Fin n → ℝ) :
      (Wᵀ *ᵥ y) ⬝ᵥ T.lap *ᵥ Wᵀ *ᵥ y + (Wᵀ *ᵥ y) ⬝ᵥ L *ᵥ Wᵀ *ᵥ y = y ⬝ᵥ y := by
    have hh := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => y ⬝ᵥ N *ᵥ y) hid
    simp only [← mulVec_mulVec, one_mulVec] at hh
    rw [dotProduct_mulVec y W, ← mulVec_transpose] at hh
    simpa only [add_mulVec,dotProduct_add] using hh
  have hid' (y : Fin n → ℝ) (e : Q.Edge) :
      a e ⬝ᵥ y = Frame.edge G ℝ (Q.label e) ⬝ᵥ Wᵀ *ᵥ y := by
    rw [dotProduct_mulVec, vecMul_transpose]
  refine ⟨a,fun e => hrad (Q.label e), ?_, ?_, ?_⟩
  · intro y
    simp_rw [hid']
    rw [← hadd y, T.energy]
    refine (Q.subset (fun i => (Frame.edge G ℝ i ⬝ᵥ Wᵀ *ᵥ y)^2) (fun e => sq_nonneg _)).trans (le_add_of_nonneg_right ?_)
    simpa using h.psd.dotProduct_mulVec_nonneg (Wᵀ *ᵥ y)
  · intro e
    let z := Wᵀ *ᵥ a e
    have hown := (h.dominates e).dotProduct_mulVec_nonneg z
    rw [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,
        smul_eq_mul,edgeForm,outer_sq] at hown
    have hz : Frame.edge G ℝ (Q.label e) ⬝ᵥ z = a e ⬝ᵥ a e := (hid' _ _).symm
    rw [hz] at hown
    have hpos : 0 ≤ z ⬝ᵥ T.lap *ᵥ z :=
      by simpa using (T.lap_pos ht).posSemidef.dotProduct_mulVec_nonneg z
    have htotal : z ⬝ᵥ T.lap *ᵥ z + z ⬝ᵥ L *ᵥ z = a e ⬝ᵥ a e := hadd _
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
