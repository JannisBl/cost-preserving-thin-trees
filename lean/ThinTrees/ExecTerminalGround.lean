module

public import ThinTrees.ExecTerminalRead

@[expose] public section

/-! # Reading the endpoint path and the grounded matrix entries -/

namespace ThinTrees.ExecTerminal
open Marginal Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open RuntimeRetained (V Coord)
open Runtime.PrizeWalk (Token)
open Runtime.PrizePath (edge edge_injective)
open Matrix

variable {m : ℕ} {O : Label m} {G D : Type} {f : Data}
  {P : Program (V O) ↥O G D} {ord : Active.Order O}

lemma endPoint_eq (ho : O.Nonempty) (hs : P.RootSetup ord) (hf : Represents P f) :
    endPoint f = vertex O (last ord ho) := by
  let l := (vertices f.1.1).filter fun v => !(f.2.1.map Prod.fst).contains v
  have hh (v : V O) :
      vertex O v ∈ f.2.1.map Prod.fst ↔ (ord v).val + 1 < Fintype.card (V O) := by
    rw [List.mem_map]
    constructor
    · rintro ⟨t,ht,he⟩
      obtain ⟨⟨i,j⟩,hi,rfl⟩ := (hf.path t).mp ht
      have h : i = v := vertex_injective O he
      subst i
      rw [hs.path] at hi
      have h' : (ord v).val + 1 = (ord j).val := (Finset.mem_filter.mp hi).2
      rw [h']
      exact (ord j).isLt
    intro h
    let j := ord.symm ⟨_,h⟩
    refine ⟨_,(hf.path _).mpr ⟨(v,j),?_,rfl⟩,rfl⟩
    simp [hs.path,j]
  have hl (z : Token) : z ∈ l ↔ z = vertex O (last ord ho) := by
    simp only [l,List.mem_filter,hf.mask,vertices_eq,List.mem_map,Bool.not_eq_true',
      Bool.eq_false_iff]
    constructor
    · rintro ⟨⟨v,_,rfl⟩,hn⟩
      apply congrArg (vertex O)
      rw [last_eq]
      rw [Ne,List.contains_iff_mem,hh] at hn
      have hl : (ord v).val < Fintype.card (V O) := (ord v).isLt
      change (ord v).val + 1 = Fintype.card (V O)
      omega
    rintro rfl
    refine ⟨⟨_,(pivots O).all _,rfl⟩,?_⟩
    rw [Ne,List.contains_iff_mem]
    exact (hh _).not.mpr (not_lt.mpr ((last_eq ord ho _).mp rfl).ge)
  have h := (hl _).mpr rfl
  change l.headD _ = _
  have hmem {l : List Token} {z : Token} (h : z ∈ l) : l.headD default ∈ l := by
    cases l with
    | nil => contradiction
    | cons => simp
  exact (hl _).mp (hmem h)

lemma sum_path (hf : Represents P f) (a : Pair → ℚ) :
    (f.2.1.map a).sum = ∑ t ∈ P.path, a (edge t) := by
  have hm : f.2.1.toFinset = P.path.image edge := by
    ext t
    rw [List.mem_toFinset,Finset.mem_image]
    exact hf.path t
  rw [← List.sum_toFinset a hf.nodup,hm,Finset.sum_image (edge_injective.injOn)]

noncomputable section

def evaluate (g : V O) (p : V O × V O) : SDP.Form (V O) →ₗ[ℝ] ℝ where
  toFun a := SDP.ground g a p.1 p.2
  map_add' a b := by
    simp [SDP.ground,Matrix.sum_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    simp [SDP.ground,Matrix.sum_apply,Finset.mul_sum,mul_assoc]

lemma unit_eq (g a i : V O) :
    (unit (vertex O g) (vertex O a) (vertex O i) : ℝ) = SDP.unit g a i := by
  by_cases h : a = g <;> by_cases hi : i = a <;>
    simp [unit,(vertex_injective O).eq_iff,h,hi,SDP.unit]

lemma pair_eq (g : V O) (p t : V O × V O) :
    (atPair (vertex O g) (edge p) (edge t):ℝ) = evaluate g p (SDP.pair t.1 t.2) := by
  change (atPair (vertex O g) (vertex O p.1,vertex O p.2) (vertex O t.1,vertex O t.2):ℝ) =
    SDP.ground g (SDP.pair t.1 t.2) p.1 p.2
  simp only [atPair,col,Rat.cast_mul,Rat.cast_sub,unit_eq]
  simp only [SDP.ground,SDP.pair,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Pi.single_apply,
    ite_mul,zero_mul,one_mul,Matrix.vecMulVec_apply,Pi.sub_apply]
  simp

lemma tri_eq (g : V O) (p : V O × V O) (t : SDP.Triple (V O)) :
    (atTri (vertex O g) (edge p) (tri O t):ℝ) = evaluate g p (SDP.triangle t) := by
  rw [SDP.triangle,map_sub,map_add,← pair_eq g p (t.1,t.2.1),← pair_eq g p (t.2.1,t.2.2),
    ← pair_eq g p (t.1,t.2.2)]
  rw [atTri,Rat.cast_sub,Rat.cast_add]
  rfl

end
end ThinTrees.ExecTerminal
