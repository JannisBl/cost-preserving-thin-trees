module

public import ThinTrees.FormWidth
public import ThinTrees.FormCenters
public import ThinTrees.Responses
public import ThinTrees.DemandSearch

@[expose] public section

/-! # The final rational rate, pruning and assembly in Lemma 2.1 -/

noncomputable section
namespace ThinTrees.Refined
open Filter Form
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

/-- With one vertex there are no nonempty trees, even when loops
are present. A family of zero quotients and the zero form suffice. -/
theorem empty_bundle {G : Graph (0+1) m} {x : EdgeVec m} (T : Pack G x t)
    (ht : 0 < t) :
    ∃ (Q : Bundle T t) (L : Matrix (Fin 0) (Fin 0) ℝ), Q.q ≤ 0 ∧ Form.Height (width (0+t)) L ∧ Q.Controls L := by
  let Q : Bundle T t := {
    q := 0
    nv := Fin.elim0
    ne := Fin.elim0
    H := fun i => Fin.elim0 i
    label := fun e => Fin.elim0 e.1
    packed := fun i => Fin.elim0 i
    subset := by
      intro w hw
      rw [Fintype.sum_sigma]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hw e)
    glue := by
      intro U _
      let W := T ⟨0,ht⟩
      have hW : W.val = ∅ := Finset.card_eq_zero.mp (Frame.tree_card G W.property.1)
      exact ⟨W.val,W.property,by simp [hW]⟩
  }
  refine ⟨Q,0,le_rfl,⟨1,by decide,Nat.one_le_pow _ _ (by decide),fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,Matrix.PosSemidef.zero,?_,?_⟩
  · intro s
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (T.nonneg s)
  · intro e
    exact Fin.elim0 e.1

/-- Use the stored numerator and denominator of the least quotient rate. -/
def retainedCount (t p d : ℕ) := p / d - 2 * up t 1 4

theorem Finished.prune {A : Refined T} (h : A.Finished) (nw : TreePackingTheorem)
    (hn : 0 < n) (ht : 0 < t) (hsmall : 205*rate t ≤ 1) :
    let k := t + (n+1)*n
    ∃ p d : ℕ, 0 < d ∧ p ≤ 2^k ∧ d ≤ 2^k ∧
      let b := retainedCount t p d
      b ≤ t ∧ (t:ℝ) - 205 * (t:ℝ)^(7/8:ℝ) ≤ b ∧
      ∃ (Q : Bundle T b) (L : Mat n), Q.q ≤ n ∧ Height (width (n+t)) L ∧ Q.Controls L := by
  obtain ⟨r,hr,hrt,hs,p,d,hd,hp,hd',he⟩ := A.minimum_strength hn ht
  let a := (t:ℝ)^(7/8:ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast ht) (by norm_num)
  have hbig : 205*a ≤ (t:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (rate_bounds ht).2.2.2.2 (by norm_num : (0:ℝ) ≤ 205)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hsmall
  have hB : (allowance t : ℝ) ≤ 2*a := allowance_bound ht
  have hlo : (t:ℝ)-200*a ≤ r := hr
  have hf : ⌊r⌋₊ = p/d := by
    rw [(eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans he),
      Nat.floor_div_natCast,Nat.floor_natCast]
  have hfloor : (⌊r⌋₊:ℝ) ≤ r := Nat.floor_le (by linarith)
  have hceil : r < (⌊r⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hle : 2 * allowance t ≤ ⌊r⌋₊ := by
    exact_mod_cast (show 2 * (allowance t:ℝ) ≤ (⌊r⌋₊:ℝ) by linarith)
  let b := retainedCount t p d
  have hb : (b:ℝ) + 2 * allowance t = ⌊r⌋₊ := by
    unfold b retainedCount
    rw [← hf,(power_parameters t).2.1,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat,sub_add_cancel]
  have hbt : (b:ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (allowance t)]
  refine ⟨p,d,hd,hp,hd',Nat.cast_le.mp hbt,?_,h.extract nw ?_⟩
  · change (t:ℝ)-205*a ≤ b
    linarith
  · intro i k part hp
    exact (mul_le_mul_of_nonneg_right (hb.le.trans hfloor)
      (Nat.cast_nonneg k)).trans (hs i k part hp)

end ThinTrees.Refined
