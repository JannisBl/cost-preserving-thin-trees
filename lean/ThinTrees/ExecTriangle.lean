module

public import ThinTrees.ExecFaceMetric

@[expose] public section

/-! # A deterministic vertex scan for the nonmetric response

List triples in vertex order. The safe-response proof uses just the
violated inequality, so every possible first witness works. -/

namespace ThinTrees.Runtime.TriangleScan
open Turing.MultiTapeTM ComputableInPolyTime Form Refined Matrix
open Centers (Query Answer query metric splitCode encQuery encAnswer)
open Deletion.Metric (Table table encTable diagonal total)
open LeafLP (Order encPair)

abbrev Id := ℕ × ℕ × ℕ
abbrev encId := encProd encUnary encPair

def triples (n : ℕ) : List Id :=
  let s := List.range (n+1)
  s.product (s.product s)

def bad (q : Query) (v : Id) :=
  let x := q.1.1.1
  let d := diagonal x.1 (total x)
  decide (d v.1 v.2.1 + d v.2.1 v.2.2 + Prices.epsilonQ x.1 x.2.1 < d v.1 v.2.2)

def failures (q : Query) := (triples q.1.1.1.1).filter (bad q)

def factor (n t : ℕ) := (2 * (up t 1 12:ℚ) * (t*n:ℕ) + 1) / Prices.epsilonQ n t

def pair (u v i j : ℕ) := Deletion.Metric.coord u v i * Deletion.Metric.coord u v j

def triangle (n t : ℕ) (v : Id) : Table :=
  (List.range n).map fun i => (List.range n).map fun j =>
    factor n t * (pair v.1 v.2.2 i j - pair v.1 v.2.1 i j - pair v.2.2 v.2.1 i j)

def answer (B : DenseLP.Machine) (q : Query) : Answer :=
  let l := failures q
  if l.length = 0 then metric B q else
    ([],triangle q.1.1.1.1 q.1.1.1.2.1 (l.getD 0 (0,0,0)))

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} (L : Order A.pool.Edge) (R : Refined.Panel A.pool)

def code (u : Refined.Triple n) : Id := (u.1.val,u.2.1.val,u.2.2.val)

lemma mem_triples (v : Id) : v ∈ triples n ↔ ∃ u : Refined.Triple n, code u = v := by
  rcases v with ⟨a,b,c⟩
  unfold triples
  dsimp only
  have mem {α β : Type} (l : List α) (k : List β) (a : α) (b : β) :
      (a,b) ∈ l.product k ↔ a ∈ l ∧ b ∈ k := List.mem_product
  simp only [mem,List.mem_range]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩),rfl⟩
  rintro ⟨⟨a,b,c⟩,he⟩
  simp only [code,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  exact ⟨a.isLt,b.isLt,c.isLt⟩

lemma bad_eq (u : Refined.Triple n) : bad (query L R) (code u) = violates R u := by
  apply Bool.eq_iff_iff.mpr
  simp only [bad,Centers.query,violates,decide_eq_true_eq,Centers.total_cast]
  change Deletion.Metric.diagonal n (table (totalQ R)) u.1.val u.2.1.val +
    Deletion.Metric.diagonal n (table (totalQ R)) u.2.1.val u.2.2.val + Prices.epsilonQ n t <
    Deletion.Metric.diagonal n (table (totalQ R)) u.1.val u.2.2.val ↔ _
  rw [Deletion.Metric.diag_eq (totalQ R) u.1 u.2.1,Deletion.Metric.diag_eq (totalQ R) u.2.1 u.2.2,
    Deletion.Metric.diag_eq (totalQ R) u.1 u.2.2]
  rfl

lemma triangle_eq (u : Refined.Triple n) : triangle n t (code u) = table (triResponse t u) := by
  simp only [triangle,code,table,tabulate_eq,List.ofFn_injective.eq_iff]
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [triResponse,triQ,pairQ,factor,pair,Deletion.Metric.coord,Deletion.Metric.unit,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.vecMulVec,Matrix.of_apply,
    Prices.coord,Prices.unitQ,Fin.ext_iff,Fin.val_succ]

theorem safe (hn : 0 < n) (ht : 0 < t) (hQ : Test (asBlocks R)) {v : Refined.Triple n}
    (hv : violates R v = true) : Safe R (triResponse t v) := by
  obtain ⟨a,b,c⟩ := v
  have h := (violates_iff R (a,b,c)).mp hv
  have hc := coeff_nn T hn ht
  constructor
  · rw [tri_eq T]
    exact (tri_integral _ _ _ _).smul (coeff_grid T _)
  · rw [tri_eq T]
    exact (tri_symm _ _ _ _).smul (star_trivial _)
  · intro s
    rw [tri_eq T]
    have hs : Marked.cut s a c - Marked.cut s a b - Marked.cut s c b ≤ 0 := by
      unfold Marked.cut
      cases s a <;> cases s b <;> cases s c <;> norm_num
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,tri,sub_mulVec,dotProduct_sub,pair_cut]
    exact (mul_nonpos_of_nonneg_of_nonpos hc hs).trans
      (mul_nonneg (by norm_num) (load_nn T s))
  · intro i j
    rw [tri_eq T,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (tri_entry _ _ _ _ _ _) hc).trans
      (by rw [mul_comm]; exact le_max_left _ _)
  · intro _
    rw [gain_cast,tri_eq T]
    let Y := totalTest (asBlocks R)
    have he : dist₀ Y b c = dist₀ Y c b := by simpa [Form.dist] using dist_symm Y 0 b c
    change dist₀ Y a b + dist₀ Y b c + Form.eps T < dist₀ Y a c at h
    rw [he] at h
    have hb : 2 * (gamma t : ℝ) * Form.size T + 1 ≤ (Y * (coeff T • tri a c b b)).trace := by
      have hs := mul_le_mul_of_nonneg_left
        (show Form.eps T ≤ dist₀ Y a c - dist₀ Y a b - dist₀ Y c b by linarith only [h]) hc
      rw [show coeff T * Form.eps T = _ from div_mul_cancel₀ _ (Form.eps_pos T hn ht).ne'] at hs
      simpa only [tri,Matrix.mul_smul,Matrix.mul_sub,trace_smul,trace_sub,smul_eq_mul,dist₀] using hs
    have hμ : margin n ≤ 1 := by
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [margin,div_le_iff₀ (by positivity)]
      nlinarith
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (allowance t)) (Hstar_nn A.pool (price_nn hQ))
    exact hμ.trans (le_add_of_le_of_nonneg (by linarith only [hb,price_sum_le hQ]) h0)

theorem correct (B : DenseLP.Machine) (hn : 0 < n) (ht : 0 < t) (hQ : Test (asBlocks R)) :
    let z := answer B (query L R)
    (z.1 = [] ∧ ∃ X : QMat n, z.2 = table X ∧ Safe R X) ∨
    (z.1 = Deletion.Visit.stopped ∧ ¬ Favorable t) ∨ ∃ w : Fault A, z.1 = splitCode w := by
  unfold answer
  dsimp only
  split
  · rename_i h
    have hp : Triangle (totalTest (asBlocks R)) (Form.eps T) := by
      intro a b c
      apply le_of_not_gt
      intro hv
      have hm : code (a,b,c) ∈ failures (query L R) :=
        List.mem_filter.mpr ⟨(mem_triples _).mpr ⟨_,rfl⟩,
          (bad_eq L R _).trans ((violates_iff R _).mpr hv)⟩
      rw [List.length_eq_zero_iff.mp h] at hm
      contradiction
    exact Centers.metric_spec L R hn hQ hp B
  rename_i h
  have hm : (failures (query L R)).getD 0 (0,0,0) ∈ failures (query L R) := by
    rw [List.getD,List.getElem?_eq_getElem (Nat.pos_of_ne_zero h)]
    exact List.getElem_mem _
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hm
  obtain ⟨u,hu⟩ := (mem_triples (n := n) _).mp hm
  rw [← hu,bad_eq] at hb
  exact Or.inl ⟨rfl,_,(congrArg (triangle n t) hu.symm).trans (triangle_eq u),safe R hn ht hQ hb⟩

end ThinTrees.Runtime.TriangleScan
