module

public import ThinTrees.MinorBits
public import ThinTrees.FramePrecision

@[expose] public section

/-! # Bit lengths of the principal systems in the frame construction

Use signed integer numerators and nonzero integer denominators. This
allows Cramer's rule without sign conventions. The bound on a sum is
linear in its length even if all denominators are different.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset Elimination

def Sized (k : ℕ) (x : ℚ) : Prop :=
  ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2^k ∧ q.natAbs ≤ 2^k ∧ x = (p:ℚ)/q

namespace Sized
variable {k l : ℕ} {x y : ℚ}

theorem mono (h : Sized k x) (he : k ≤ l) : Sized l x := by
  obtain ⟨p,q,hq,hp,hq',h⟩ := h
  have hle : 2^k ≤ 2^l := Nat.pow_le_pow_right (by decide) he
  exact ⟨p,q,hq,hp.trans hle,hq'.trans hle,h⟩

theorem zero (k : ℕ) : Sized k 0 :=
  ⟨0,1,by norm_num,by simp,by simpa using Nat.one_le_pow k 2 (by decide),by simp⟩

theorem one (k : ℕ) : Sized k 1 := by
  have h : (1:ℤ).natAbs ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  exact ⟨1,1,by norm_num,h,h,by simp⟩

theorem nat (k : ℕ) : Sized k k :=
  ⟨k,1,by norm_num,by simpa using Nat.lt_two_pow_self (n := k) |>.le,
    Nat.one_le_pow _ _ (by decide),by simp⟩

theorem neg (h : Sized k x) : Sized k (-x) := by
  obtain ⟨p,q,hq,hp,hq',rfl⟩ := h
  exact ⟨-p,q,hq,by simpa using hp,hq',by simp [neg_div]⟩

theorem inv (h : Sized k x) : Sized k x⁻¹ := by
  obtain ⟨p,q,hq,hp,hq',rfl⟩ := h
  by_cases he : p = 0
  · simpa [he] using zero k
  exact ⟨q,p,he,hq',hp,by rw [inv_div]⟩

theorem mul (hx : Sized k x) (hy : Sized l y) : Sized (k+l) (x*y) := by
  obtain ⟨p,q,hq,hp,hq',rfl⟩ := hx
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := hy
  refine ⟨p*a,q*b,mul_ne_zero hq hb,?_,?_,by push_cast; rw [div_mul_div_comm]⟩
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hp ha
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hq' hb'

theorem div (hx : Sized k x) (hy : Sized l y) : Sized (k+l) (x/y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv

theorem add (hx : Sized k x) (hy : Sized l y) : Sized (k+l+1) (x+y) := by
  obtain ⟨p,q,hq,hp,hq',rfl⟩ := hx
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := hy
  refine ⟨p*b+a*q,q*b,mul_ne_zero hq hb,?_,?_,?_⟩
  · apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,mul_comm a.natAbs,pow_succ,pow_add,mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hp hb') (Nat.mul_le_mul hq' ha)
  · rw [Int.natAbs_mul,pow_succ,pow_add]
    exact (Nat.mul_le_mul hq' hb').trans (Nat.le_mul_of_pos_right _ (by decide))
  · push_cast
    rw [div_add_div _ _ (by exact_mod_cast hq) (by exact_mod_cast hb)]
    ring

theorem sum {α : Type} (s : Finset α) {f : α → ℚ} (h : ∀ i, Sized k (f i)) :
    Sized (s.card*(k+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_comm (f i),Nat.succ_mul,← add_assoc]
    exact ih.add (h i)

theorem total {n : ℕ} {f : Fin n → ℚ} (h : ∀ i, Sized k (f i)) :
    Sized (n*(k+1)) (∑ i, f i) := by
  simpa using sum univ h

theorem cast {p q : ℤ} (hq : q ≠ 0) (h₁ : p.natAbs ≤ 2^k) (h₂ : q.natAbs ≤ 2^k)
    (he : (x:ℝ) = (p:ℝ) / q) : Sized k x :=
  ⟨p,q,hq,h₁,h₂,by exact_mod_cast he⟩

end Sized

variable {n m b : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}

theorem matrix_entry (h : Form.Height b (castM A)) (i j : Fin n) : Sized b (A i j) := by
  obtain ⟨d,hd,hb,hg,hv⟩ := h
  obtain ⟨z,hz⟩ := hg i j
  have h := hv i j
  rw [hz] at h
  refine Sized.cast (p := z) (q := d) (by omega) ?_ (by simpa using hb) ?_
  · rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
    exact_mod_cast h
  · rw [Int.cast_natCast,eq_div_iff (by positivity),mul_comm]
    exact hz

theorem solution_size (hp : (castM A).PosDef) (h : Form.Height b (castM A))
    (i : Fin n) (j : ↥(Iio i)) : Sized (Form.minorBits n b) (sol A i j) := by
  let M := (castM A).submatrix (fun k : ↥(Iio i) => k.val) (fun k : ↥(Iio i) => k.val)
  have hm : M.PosDef := hp.submatrix Subtype.val_injective
  have hu := isUnit_iff_ne_zero.mpr hm.det_pos.ne'
  have hq : (Elimination.minor A i).PosDef := (pos A hp).submatrix Subtype.val_injective
  have hs : Elimination.minor A i *ᵥ sol A i = (fun k : ↥(Iio i) => A k i) := by
    rw [sol,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq.det_pos.ne'),one_mulVec]
  let v := fun k => (sol A i k : ℝ)
  have he : M *ᵥ v = (fun k : ↥(Iio i) => castM A k i) := by
    ext k
    simpa [mulVec,dotProduct,Elimination.minor,M,v,castM,Matrix.map_apply] using
      congrArg (fun a : ℚ => (a:ℝ)) (congrFun hs k)
  obtain ⟨p,q,hq',h₁,h₂,hm'⟩ := h.principal_solution (fun k : ↥(Iio i) => k.val) i hu j
  rw [← he,mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec] at hm'
  refine (Sized.cast hq' h₁ h₂ (x := sol A i j) hm').mono ?_
  have hle : Fintype.card ↥(Iio i) ≤ n := by
    exact (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun k : Fin n => k ∈ Iio i))).trans (Fintype.card_fin n).le
  unfold Form.minorBits
  gcongr

def rowBits (n b : ℕ) := Form.minorBits n b + 1

theorem row_size (hp : (castM A).PosDef) (h : Form.Height b (castM A))
    (i j : Fin n) : Sized (rowBits n b) (Elimination.row A i j) := by
  have hs : Sized 0 ((Pi.single i 1 : Fin n → ℚ) j) := by
    rw [Pi.single_apply]; split
    · exact Sized.one _
    exact Sized.zero _
  have ht : Sized (Form.minorBits n b) (pad A i j) := by
    unfold pad; split
    · exact solution_size hp h i _
    exact Sized.zero _
  simpa only [zero_add,rowBits,Elimination.row,Pi.sub_apply,sub_eq_add_neg] using hs.add ht.neg

def pivotBits (n b : ℕ) := n*(rowBits n b + n*(b + rowBits n b + 1) + 1)

theorem pivot_size (hp : (castM A).PosDef) (h : Form.Height b (castM A))
    (i : Fin n) : Sized (pivotBits n b) (pivot A i) := by
  exact Sized.total fun j => (row_size hp h i j).mul
    (Sized.total fun k => (matrix_entry h j k).mul (row_size hp h i k))

theorem edge_size (G : Graph (n+1) m) (e : Fin m) (i : Fin n) : Sized 1 (edge G ℚ e i) := by
  have hu (v : Fin (n+1)) : Sized 0 (unitAt ℚ v i) := by
    cases v using Fin.cases
    · exact Sized.zero _
    simp [unitAt,Pi.single_apply]
    split
    · exact Sized.one _
    exact Sized.zero _
  simpa only [edge,Pi.sub_apply,sub_eq_add_neg] using (hu (G.src e)).add (hu (G.dst e)).neg

def coeffBits (n b : ℕ) := n*(rowBits n b + 1 + 1)

theorem dot_size (hp : (castM A).PosDef) (h : Form.Height b (castM A))
    (G : Graph (n+1) m) (e : Fin m) (i : Fin n) :
    Sized (coeffBits n b) (Elimination.row A i ⬝ᵥ edge G ℚ e) :=
  Sized.total fun j => (row_size hp h i j).mul (edge_size G e j)

end ThinTrees.Frame
