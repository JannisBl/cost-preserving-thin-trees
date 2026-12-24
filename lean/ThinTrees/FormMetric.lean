module

public import ThinTrees.Auxiliary
public import ThinTrees.MarkedData

@[expose] public section

/-! # Grounded path and trace estimates for the matrix responses in Section 2.6 -/

noncomputable section
namespace ThinTrees.Form

open Matrix Finset
open scoped MatrixOrder
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vertex (n : ℕ) := Fin (n+1)

def direction (a b : Vertex n) := Frame.unitAt ℝ a - Frame.unitAt ℝ b
def pair (a b : Vertex n) := vecMulVec (direction a b) (direction a b)
def dist₀ (Y : Mat n) (a b : Vertex n) := (Y * pair a b).trace
def dist (Y : Mat n) (ε : ℝ) (a b : Vertex n) :=
  dist₀ Y a b + if a = b then 0 else ε

theorem pair_psd (a b : Vertex n) : (pair a b).PosSemidef := by
  simpa [pair] using posSemidef_vecMulVec_self_star (direction a b)

theorem direction_dot (a b : Vertex n) (z : Fin n → ℝ) :
    direction a b ⬝ᵥ z =
      Fin.cons (α := fun _ => ℝ) 0 z a - Fin.cons (α := fun _ => ℝ) 0 z b := by
  have he (c : Vertex n) : Frame.unitAt ℝ c ⬝ᵥ z = Fin.cons (α := fun _ => ℝ) 0 z c := by
    cases c using Fin.cases <;> simp [Frame.unitAt,single_dotProduct]
  rw [direction,sub_dotProduct,he,he]

theorem pair_cut (s : Vertex n → Bool) (a b : Vertex n) :
    ground s ⬝ᵥ pair a b *ᵥ ground s = Marked.cut s a b := by
  have hg (c : Vertex n) :
      Fin.cons (α := fun _ => ℝ) 0 (ground s) c = if s c ≠ s 0 then 1 else 0 := by
    cases c using Fin.cases <;> simp [ground]
  rw [pair,outer_sq,direction_dot,hg,hg]
  unfold Marked.cut
  cases s a <;> cases s b <;> cases s 0 <;> norm_num

theorem pair_entry (a b : Vertex n) (i j : Fin n) : |pair a b i j| ≤ 1 := by
  have hu (v : Vertex n) (k : Fin n) : Frame.unitAt ℝ v k = 0 ∨ Frame.unitAt ℝ v k = 1 := by
    cases v using Fin.cases with
    | zero => simp [Frame.unitAt]
    | succ l => by_cases h : k = l <;> simp [Frame.unitAt,h]
  have hd (k : Fin n) : |direction a b k| ≤ 1 := by
    rcases hu a k with ha|ha <;> rcases hu b k with hb|hb <;>
      norm_num [direction,ha,hb]
  rw [pair,vecMulVec_apply,abs_mul]
  exact (mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _)).trans (by simpa using hd j)

theorem trace_product_nonneg {Y A : Mat n} (hy : Y.PosSemidef) (ha : A.PosSemidef) :
    0 ≤ (Y * A).trace := by
  let U := CFC.sqrt Y
  have hu : U.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)
  have hu2 : U * U = Y := by rw [← sq]; exact CFC.sq_sqrt Y hy.nonneg
  have hh := (ha.mul_mul_conjTranspose_same U).trace_nonneg
  rwa [hu.isHermitian.eq,trace_mul_comm,← Matrix.mul_assoc,hu2] at hh

theorem dist₀_le {Y : Mat n} (hy : Y.PosSemidef) (a b : Vertex n) :
    dist₀ Y a b ≤ 2 * Y.trace := by
  have hp : ((2 : ℝ) • (1 : Mat n) - pair a b).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨((isHermitian_one (n := Fin n)).smul (star_trivial _)).sub
      (pair_psd a b).isHermitian,fun v => ?_⟩
    simp only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,pair,outer_sq,direction_dot]
    let z : Vertex n → ℝ := Fin.cons 0 v
    have hv (c : Vertex n) : z c ^ 2 ≤ v ⬝ᵥ v := by
      cases c using Fin.cases with
      | zero => simp [z]; exact sum_nonneg fun i _ => mul_self_nonneg _
      | succ i =>
        simpa [z,sq,dotProduct] using
          (single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
    change 0 ≤ 2 * _ - (z a - z b) ^ 2
    by_cases h : a = b
    · subst b
      nlinarith only [hv a,sq_nonneg (z a)]
    have hs : z a ^ 2 + z b ^ 2 ≤ v ⬝ᵥ v := by
      cases a using Fin.cases with
      | zero => simpa [z] using hv b
      | succ i =>
        cases b using Fin.cases with
        | zero => simpa [z] using hv i.succ
        | succ j =>
          have hij : i ≠ j := fun he => h (congrArg Fin.succ he)
          simpa [z,dotProduct,sq,hij] using sum_le_sum_of_subset_of_nonneg
            (f := fun k => v k ^ 2) (subset_univ {i,j}) (fun k _ _ => sq_nonneg _)
    nlinarith only [hs,sq_nonneg (z a + z b)]
  have hh := trace_product_nonneg hy hp
  simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,trace_sub,trace_smul,
    smul_eq_mul,sub_nonneg,dist₀] using hh

theorem dist₀_nn {Y : Mat n} (hy : Y.PosSemidef) (a b : Vertex n) :
    0 ≤ dist₀ Y a b := trace_product_nonneg hy (pair_psd _ _)

@[simp] theorem dist₀_self (Y : Mat n) (a : Vertex n) : dist₀ Y a a = 0 := by
  simp [dist₀,pair,direction]

theorem dist_symm (Y : Mat n) (ε : ℝ) (a b : Vertex n) : dist Y ε a b = dist Y ε b a := by
  have he : pair a b = pair b a := by
    unfold pair direction
    rw [← neg_sub (Frame.unitAt ℝ b) (Frame.unitAt ℝ a)]
    ext i j
    simp only [vecMulVec_apply,Pi.neg_apply,neg_mul_neg]
  simp only [dist,dist₀,he,eq_comm]

theorem dist_triangle {Y : Mat n} {ε : ℝ} (h : ∀ a b c, dist₀ Y a c ≤
    dist₀ Y a b + dist₀ Y b c + ε) (a b c : Vertex n) :
    dist Y ε a c ≤ dist Y ε a b + dist Y ε b c := by
  by_cases hab : a = b
  · subst b; simp [dist]
  by_cases hbc : b = c
  · subst c; simp [dist]
  have hp := h a a a
  simp at hp
  simp only [dist, ite_eq_right hab, ite_eq_right hbc]
  split <;> linarith only [h a b c,hp]

/-- The fundamental cut at each edge gives the signed incidence of that
edge on all grounded paths. -/
private theorem path_sign {U : Finset (Fin m)} (hu : U ∈ G.trees) (e : U) :
    ∃ z : Fin n → ℝ, (∀ j, z j ^ 2 ≤ 1) ∧
      ∀ f : U, Frame.edge G ℝ f ⬝ᵥ z = if e = f then 1 else 0 := by
  obtain ⟨s,hc,hs⟩ := hu.2 e e.property
  let v : Vertex n → ℝ := fun i => if s i = s (G.src e) then 1 else 0
  let z : Fin n → ℝ := fun i => v i.succ - v 0
  have hz (a : Vertex n) : Fin.cons (α := fun _ => ℝ) 0 z a = v a - v 0 := by
    cases a using Fin.cases <;> simp [z]
  refine ⟨z,fun j => ?_,fun f => ?_⟩
  · unfold z v
    split_ifs <;> norm_num
  rw [Frame.edge_dot,hz,hz,sub_sub_sub_cancel_right]
  by_cases he : e = f
  · subst f
    unfold Graph.Cross at hc
    simp [v,hc.symm]
  have hsf : s (G.src f) = s (G.dst f) := by
    by_contra hx
    exact he (Subtype.ext (hs f f.property hx).symm)
  simp [v,hsf,he]

private theorem path_expansion {U : Finset (Fin m)} (hu : U ∈ G.trees)
    (z : Fin n → ℝ) (j : Fin n) :
    ∃ f : U → ℝ, (∀ e, f e ^ 2 ≤ 1) ∧ z j = ∑ e, f e * (Frame.edge G ℝ e ⬝ᵥ z) := by
  choose w hw hw' using path_sign hu
  let y := z - ∑ e : U, (Frame.edge G ℝ e ⬝ᵥ z) • w e
  have hy (e : U) : Frame.edge G ℝ e ⬝ᵥ y = 0 := by
    simp [y,dotProduct_sub,dotProduct_sum,dotProduct_smul,hw']
  have hyj : y j = 0 := by
    by_contra hne
    let u : Vertex n → ℝ := Fin.cons 0 y
    let s : Vertex n → Bool := fun a => decide (u a = 0)
    obtain ⟨e,he,hcut⟩ := hu.1 s ⟨0,j.succ,by simp [s,u,hne]⟩
    have hh := hy ⟨e,he⟩
    rw [Frame.edge_dot] at hh
    have hh' : u (G.src e) = u (G.dst e) := sub_eq_zero.mp hh
    exact hcut (by simp [s,hh'])
  refine ⟨fun e => w e j,fun e => hw e j,?_⟩
  simpa [y,Finset.sum_apply,mul_comm,sub_eq_zero] using hyj

theorem path_energy (T : Pack G x t) (ht : 0 < t) (z : Fin n → ℝ) :
    z ⬝ᵥ z ≤ (n:ℝ)^2 * (z ⬝ᵥ T.lap *ᵥ z) := by
  let i : Fin t := ⟨0,ht⟩
  let U := (T i).val
  have hu : U ∈ G.trees := (T i).property.1
  let d := fun e => (Frame.edge G ℝ e ⬝ᵥ z)^2
  have hs : (∑ e : U, d e) ≤ z ⬝ᵥ T.lap *ᵥ z := by
    rw [Finset.sum_coe_sort,T.energy]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (f := fun e => (T.usage e : ℝ) * d e)
      (fun e _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    refine sum_le_sum fun e he => ?_
    have hh : 1 ≤ T.usage e := by
      have hh := single_le_sum (f := fun j => mark (T j).val e)
        (fun j _ => Nat.zero_le _) (mem_univ i)
      rwa [show mark (T i).val e = 1 from by simp [mark, show e ∈ (T i).val from he]] at hh
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hh)
  have hz (j : Fin n) : z j ^ 2 ≤ (n:ℝ) * (z ⬝ᵥ T.lap *ᵥ z) := by
    obtain ⟨f,hf,he⟩ := path_expansion hu z j
    rw [he]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ hs
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    simpa [Frame.tree_card G hu] using sum_le_sum (s := univ) fun e _ => hf e
  simpa [sq,dotProduct,mul_assoc] using sum_le_sum (s := univ) fun j _ => hz j

theorem D₀_lower (T : Pack G x t) (ht : 0 < t) {Y : Mat n}
    (hy : Y.PosSemidef) (h1 : Y.trace = 1) :
    1 ≤ (n:ℝ)^2 * (Y * T.lap).trace := by
  have hp : ((n:ℝ)^2 • T.lap - 1).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨((T.lap_pos ht).isHermitian.smul (star_trivial _)).sub isHermitian_one, fun z => ?_⟩
    simpa only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg] using path_energy T ht z
  simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,trace_sub,trace_smul,h1,
    smul_eq_mul,sub_nonneg] using trace_product_nonneg hy hp

def length (T : Pack G x t) (d : Vertex n → Vertex n → ℝ) :=
  ∑ e, (T.usage e : ℝ) * d (G.src e) (G.dst e)

def size (T : Pack G x t) : ℝ := ∑ e, (T.usage e : ℝ)

theorem length_dist₀ (T : Pack G x t) (Y : Mat n) :
    length T (dist₀ Y) = (Y * T.lap).trace := by
  simp only [Pack.lap,Frame.S,Frame.form,Matrix.mul_sum,Matrix.mul_smul,trace_sum,
    trace_smul,smul_eq_mul]
  rfl

theorem length_nn (T : Pack G x t) {d : Vertex n → Vertex n → ℝ} (hd : ∀ a b, 0 ≤ d a b) :
    0 ≤ length T d := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hd _ _)

theorem length_dist_le (T : Pack G x t) (Y : Mat n) {ε : ℝ} (hε : 0 ≤ ε) :
    length T (dist Y ε) ≤ (Y * T.lap).trace + size T * ε := by
  rw [← length_dist₀,size,length,length,Finset.sum_mul,← Finset.sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [dist,mul_add]
  gcongr
  split <;> simp_all

end ThinTrees.Form
