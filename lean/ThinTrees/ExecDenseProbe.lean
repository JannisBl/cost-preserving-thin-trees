module

public import ThinTrees.ExecDenseNetwork

@[expose] public section

/-! # Testing an exclusion by forced-pair cuts -/

namespace ThinTrees.Runtime.ExecSites.Dense
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP.IntegerCut CostLP.IntegerCut.EK
open Deletion.Orient (Quotient encQuotient)
open LeafLP (encPair)
open Site.DenseSearch (answers accept)

def inside (g : Quotient) (s : List Bool) :=
  g.2.map fun e => s.getD e.1 false && s.getD e.2 false

theorem inside_time : ComputableInPolyTime (fun p => inside p.1 p.2)
    (encProd encQuotient encBits) encBits := by
  have h := fst (encProd encQuotient encBits) encPair
  have e := snd (encProd encQuotient encBits) encPair
  unfold inside
  apply mapToBitsWithInput (fst encQuotient encBits).snd'
  exact bool_and' (bitsGetDWithInput h.snd' e.fst' false) (bitsGetDWithInput h.snd' e.snd' false)

variable (U : UniformProgram)

def good (z : Probe) (w : ℕ × ℕ) :=
  let a := z.1.2.1
  let b := z.1.2.2
  let s := (Binary.solve U (build (z,w))).1
  z.2.getD w.1 false && z.2.getD w.2 false && decide (w.1 ≠ w.2) &&
    decide (a * pop s ≤ b * pop (inside z.1.1 s) + a)

def probe (z : Probe) :=
  let l := List.range z.1.1.1
  (l.product l).any (good U z)

theorem good_time : ComputableInPolyTime (fun p => good U p.1 p.2) encPairJob encBool := by
  have x := fst encProbe encPair
  have e := snd encProbe encPair
  have a := x.fst'.snd'.fst'
  have b := x.fst'.snd'.snd'
  have s := ((Binary.solve_time U).comp build_time).fst'
  have t := inside_time.comp (x.fst'.fst'.prod s)
  have u := bitsGetDWithInput x.snd' e.fst' false
  have v := bitsGetDWithInput x.snd' e.snd' false
  exact bool_and' (bool_and' (bool_and' u v) (decide_ne e.fst' e.snd'))
    (binary_le' (binary_mul' a (pop_time.comp s)) (binary_add' (binary_mul' b (pop_time.comp t)) a))

theorem probe_time : ComputableInPolyTime (probe U) encProbe encBool := by
  have h := unary_range' (fst encJob encBits).fst'.fst'
  exact anyWithInput (test := good U) (LeafLP.product_time h h) (good_time U)

variable {n m : ℕ} (G : Graph n m) (a b : ℕ) (S : Finset (Fin n))

theorem inside_eq : inside (graph G) (maskOf S) = maskOf (G.inside S) := by
  simp only [inside,graph,List.map_ofFn,Function.comp_def,mask_lookup]
  unfold maskOf
  apply congrArg List.ofFn
  funext i
  simp [Graph.mem_inside]

theorem good_eq (u v : Fin n) :
    good U ((graph G,a,b),maskOf S) (u.val,v.val) =
      accept G a b S ((u,v),edmondsKarp.solve (Site.DenseSearch.network G a b S u v)) := by
  simp only [good,build_eq,Binary.solve_request,mask_lookup]
  let c := edmondsKarp.solve (Site.DenseSearch.network G a b S u v)
  change (_ && _ && _ && decide (a * pop (maskOf c.1) ≤ b * pop (inside (graph G) (maskOf c.1)) + a)) =
    accept G a b S ((u,v),c)
  apply Bool.eq_iff_iff.mpr
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,inside_eq,pop_mask,ne_eq,Fin.val_inj,and_assoc]

theorem probe_eq :
    probe U ((graph G,a,b),maskOf S) = (answers edmondsKarp G a b S).any (accept G a b S) := by
  apply Bool.eq_iff_iff.mpr
  change ((List.range n).product (List.range n)).any _ = true ↔ _
  simp only [answers,List.any_eq_true,List.mem_map,exists_exists_and_eq_and]
  constructor
  · rintro ⟨⟨i,j⟩,h,he⟩
    obtain ⟨hu,hv⟩ := List.mem_product.mp h
    let u : Fin n := ⟨i,List.mem_range.mp hu⟩
    let v : Fin n := ⟨j,List.mem_range.mp hv⟩
    exact ⟨(u,v),List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,
      (good_eq U G a b S u v).symm.trans he⟩
  rintro ⟨⟨u,v⟩,_,he⟩
  exact ⟨(u.val,v.val),List.mem_product.mpr ⟨List.mem_range.mpr u.isLt,List.mem_range.mpr v.isLt⟩,
    (good_eq U G a b S u v).trans he⟩

end ThinTrees.Runtime.ExecSites.Dense
