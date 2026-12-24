module

public import ThinTrees.RoundCount
public import ThinTrees.SizedAuxiliary

@[expose] public section

/-! # Height of the exact averaged matrix sent to the frame routine -/

noncomputable section
namespace ThinTrees
open Matrix Finset Form
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

theorem Form.Height.weaken {ι : Type*} {X : Matrix ι ι ℝ} {b c : ℕ} (h : Height b X)
    (bc : b ≤ c) : Height c X := by
  obtain ⟨d,hd,hle,hg,hh⟩ := h
  exact ⟨d,hd,hle.trans (Nat.pow_le_pow_right (by decide) bc),hg,fun i j =>
    (hh i j).trans (pow_le_pow_right₀ (by norm_num) bc)⟩

theorem Pool.edge_count (P : Pool T) : Fintype.card P.Edge ≤ t*n := by
  have he : (Fintype.card P.Edge:ℝ) ≤ Form.size T := by
    simpa [Form.size] using P.subset (fun _ => 1) (fun _ => by norm_num)
  rw [size_trees] at he
  exact_mod_cast he

namespace Refined

def width (z : ℕ) := roundLimit z z + (2*(z*z))^2 + z*(22*(z*z))

theorem inverse_poly : Time.Poly (fun z => inverseRate z z) := by
  unfold inverseRate
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.pow | apply Time.Poly.add | apply Time.Poly.mul

theorem round_poly : Time.Poly (fun z => roundLimit z z) :=
  ((Time.Poly.const 16).mul (Time.Poly.id.mul ((Time.Poly.id.mul .id).add (.const 1)))).mul
    (inverse_poly.pow 2)

theorem width_poly : Time.Poly width :=
  (round_poly.add (((Time.Poly.const 2).mul (.mul .id .id)).pow 2)).add
    (.mul .id ((Time.Poly.const 22).mul (.mul .id .id)))

theorem horizon (P : Pool T) {z : ℕ} (hn : n ≤ z) (ht : t ≤ z) :
    rounds P ≤ roundLimit z z := by
  apply (rounds_le P).trans
  unfold roundLimit inverseRate
  gcongr

/-- Singleton cuts of the original graph test every diagonal entry. -/
theorem trace_bound {L : Mat n}
    (hc : ∀ s, ground s ⬝ᵥ L *ᵥ ground s ≤ 22 * T.load s) :
    L.trace ≤ (n*(22*(t*n)):ℕ) := by
  have hd (i : Fin n) : L i i ≤ 22*((t:ℝ)*n) := by
    let s := fun v : Fin (n+1) => decide (v = i.succ)
    have he : ground s = Pi.single i 1 := by
      ext j
      simp [s,ground,Pi.single_apply,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero i)]
    have h := hc s
    rw [he,mulVec_single_one,single_dotProduct,one_mul,col_apply] at h
    apply h.trans
    rw [← size_trees T]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)) (by norm_num)
  simpa [Matrix.trace] using sum_le_sum (s := univ) (fun i _ => hd i)

theorem mean_height (P : Pool T) {L : ℕ → Mat n} (hT : 0 < rounds P)
    (hg : ∀ j < rounds P, Form.OnGrid (denominator (Fintype.card P.Edge)) (L j))
    (hp : (mean (rounds P) L).PosSemidef)
    (hc : ∀ s, ground s ⬝ᵥ mean (rounds P) L *ᵥ ground s ≤ 22 * T.load s) :
    Height (width (n+t)) (mean (rounds P) L) := by
  let b := rounds P + (2 * Fintype.card P.Edge)^2
  let D := rounds P * denominator (Fintype.card P.Edge)
  have hd : 0 < D := Nat.mul_pos hT (denominator_pos _)
  have hb : D ≤ 2^b := by
    unfold b; rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (denominator_bound _)
  have hg' : Form.OnGrid D (mean (rounds P) L) := by
    have hr : Form.Clears (rounds P) (rounds P : ℝ)⁻¹ :=
      ⟨1,by rw [mul_inv_cancel₀ (by positivity),Int.cast_one]⟩
    exact fun i j => hr.mul (Form.OnGrid.sum (s := range (rounds P)) (f := L)
      (fun k hk => hg k (mem_range.mp hk)) i j)
  have hn : n ≤ n+t := by omega
  have ht : t ≤ n+t := by omega
  have hc' := P.edge_count.trans (Nat.mul_le_mul ht hn)
  apply Height.weaken (b := b + n*(22*(t*n)))
  · refine ⟨D,hd,hb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),hg',?_⟩
    intro i j
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<D),pow_add]
    apply mul_le_mul (by exact_mod_cast hb) _ (abs_nonneg _) (by positivity)
    exact (Taylor.entry_bound hp i j).trans ((trace_bound hc).trans
      (by exact_mod_cast Nat.lt_two_pow_self.le))
  · have hr := horizon P hn ht
    unfold width b
    gcongr

/-- Preserve the height bound and number of quotients through the
deletion test and the final restriction to a packing. -/
theorem Finished.extract {A : Refined T} (h : A.Finished) (nw : TreePackingTheorem) {b : ℕ}
    (hs : A.pool.Strength (b + 2*(allowance t : ℝ))) :
    ∃ (Q : Bundle T b) (L : Mat n),
      Q.q ≤ n ∧ Height (width (n+t)) L ∧ Q.Controls L := by
  obtain ⟨_,_,_,ht,L,p,hist,Y,keep,rfl,_,_,hL,hcut,hdom,hbad⟩ := h
  obtain ⟨Q,hq,hQ⟩ := A.pool.trim nw keep hbad hs
  have hh := mean_height A.pool ht (fun j hj => (hist j hj).1.grid) hL hcut
  refine ⟨Q,_,hq.le.trans A.size,hh,hL,hcut,fun e => ?_⟩
  obtain ⟨f,hf,heq⟩ := hQ e
  rw [heq]
  have hγ : (t:ℝ)^(1/12:ℝ) ≤ gamma t := Nat.le_ceil _
  have haux := (record_psd A.pool f).smul
    (show 0 ≤ (gamma t : ℝ)/2 - (t:ℝ)^(1/12:ℝ)/2 by linarith)
  have hsum := (hdom f hf).add haux
  rw [sub_smul] at hsum
  unfold record at hsum
  convert hsum using 1
  abel

end Refined
end ThinTrees
