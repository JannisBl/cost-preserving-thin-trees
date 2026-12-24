module

public import ThinTrees.ExecAuxiliaryPack
public import ThinTrees.ExecSitesPrune

@[expose] public section

/-! # Tree masks for the records selected in the successful trial

Read the masks from the same transfer computations as the projection
used for signing. The j-th output is the union of the original labels
of the j-th trees at the different quotients. -/

namespace ThinTrees.Runtime.ExecAuxiliary
open Turing.MultiTapeTM ComputableInPolyTime ExecSites
open InitialPacking (Row encRow encRows uses merge merge_time)
open Marginal PackingAlgorithm Finset Refined

def transfer (p : Done) (i : ℕ) : Row :=
  let x := p.1
  let l := x.2.2.1
  let c := l.getD i default
  let b := ExecSites.count x.2.1 l
  let s := keep l p.2.2.2 i
  (c.2.1,Transfer.solve (c.1.1,x.2.1,1,b,Repacking.keys s))

def masks (p : Done) : Face.Trees :=
  let l := p.1.2.2.1
  let r := (List.range l.length).map (transfer p)
  let b := ExecSites.count p.1.2.1 l
  (List.range b).map fun j => merge r p.1.1.2.length j

theorem transfer_time : ComputableInPolyTime (fun p => transfer p.1 p.2)
    (encProd encDone encUnary) encRow := by
  have p := fst encDone encUnary
  have i := snd encDone encUnary
  have l := p.fst'.snd'.snd'.fst'
  have t := p.fst'.snd'.fst'
  have c := listGetDWithInput l i default
  have b := count_time t l
  have s := keep_time l p.snd'.snd'.snd' i
  have g := Deletion.Orient.binary_time.comp c.fst'.fst'
  have h := Transfer.solve_time.comp (g.prod ((unary_to_binary.comp t).prod
    ((const 1).prod (b.prod (Repacking.keys_time.comp s)))))
  have a : ComputableInPolyTime id Deletion.encIds (encList encNat) := by
    simpa [Function.comp_def] using unary_to_binary.map
  exact (a.comp c.snd'.fst').prod h

theorem masks_time : ComputableInPolyTime masks encDone Face.encTrees := by
  have x := fst encTrial encReport
  have l := x.snd'.snd'.fst'
  have b := count_time x.snd'.fst' l
  have r := listTabulate (g := transfer) l.length_list' transfer_time
  have p := fst encDone encUnary
  unfold masks
  apply listTabulate b
  exact merge_time.comp ((r.comp p).prod (p.fst'.fst'.snd'.length_list'.prod (snd _ _)))

noncomputable section
variable {n m b t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (A : Refined T) (V : ∀ i, Family (A.pool.ne i) b)

def row (i : Fin A.pool.q) : Row :=
  (List.ofFn fun d => (A.pool.label ⟨i,d⟩).val,List.ofFn fun j => maskOf (V i j))

theorem uses_row (j : Fin b) (e : Fin m) (i : Fin A.pool.q) :
    uses ((j.val,e.val),row A V i) = true ↔
      ∃ f ∈ V i j, A.pool.label ⟨i,f⟩ = e := by
  simp only [uses,row,List.length_ofFn,lookup,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨u,hu,ha,hb⟩
    let f : Fin (A.pool.ne i) := ⟨u,hu⟩
    rw [show u = f.val from rfl,mask_lookup,decide_eq_true_eq] at ha
    have hb := of_decide_eq_true hb
    rw [show u = f.val from rfl,lookup] at hb
    exact ⟨f,ha,Fin.ext hb⟩
  rintro ⟨f,hf,rfl⟩
  exact ⟨f.val,f.isLt,by rw [mask_lookup,decide_eq_true hf],decide_eq_true (lookup _ _ _)⟩

theorem merge_row (j : Fin b) :
    merge (List.ofFn (row A V)) m j.val = maskOf (unionLabels A V j) := by
  rw [InitialPacking.merge,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_ofFn,decide_eq_true_eq,unionLabels,records,mem_image]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    obtain ⟨f,hf,he⟩ := (uses_row A V j e i).mp h
    exact ⟨⟨i,f⟩,mem_sigma.mpr ⟨mem_univ _,hf⟩,he⟩
  rintro ⟨⟨i,f⟩,hf,he⟩
  exact ⟨_,⟨i,rfl⟩,(uses_row A V j e i).mpr ⟨f,(mem_sigma.mp hf).2,he⟩⟩

variable (v : Prices A) (hn : 0 < n) (ht : 0 < t) (H : History A.pool)
  (hv : ValidHistory H (rounds A.pool)) (hb : 1 ≤ v.count hn)

include ht hv hb in
theorem transfer_row (i : Fin A.pool.q) :
    transfer (done A v H) i.val =
      row A (fun k => (A.pool.projected (retained H) (solvers A) (v.count hn) k).1) i := by
  have hi : (family A v).getD i.val default = cell (A.site i) (v.atSite i) := lookup _ _ _
  rw [transfer,done]
  simp only [hi,count_eq A v hn ht,cell]
  erw [keep_eq A v H i,transfer_eq A v hn ht H hv hb i]
  rfl

theorem masks_spec :
    let C := pruned A hn ht H hv v (solvers A) hb
    ∃ W : Pack G (real z) C.b, masks (done A v H) = Face.trees W ∧
      ∀ e, W.usage e = multiplicity C.Q e := by
  intro C
  let V := fun i => (A.pool.projected (retained H) (solvers A) (v.count hn) i).1
  have hV (i) : Valid (A.pool.H i) (mark (A.pool.selected (retained H) i)) (V i) :=
    (A.pool.projected_spec (retained H) (solvers A) (readout H hn hv).2.2.2.2
      (v.supports hn ht hb) hb (v.count_le hn ht) i).1
  refine ⟨glued A V hV,?_,glued_usage A V hV⟩
  have hl : (family A v).length = A.pool.q := List.length_ofFn
  change (List.range (ExecSites.count t (family A v))).map (fun j =>
    merge ((List.range (family A v).length).map (transfer (done A v H)))
      (point G z).2.length j) = _
  rw [count_eq A v hn ht,hl,tabulate_eq,tabulate_eq]
  simp only [transfer_row A v hn ht H hv hb,show (point G z).2.length = m from List.length_ofFn,
    merge_row]
  rfl

end
end ThinTrees.Runtime.ExecAuxiliary
