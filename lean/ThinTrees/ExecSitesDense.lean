module

public import ThinTrees.ExecDenseScan

@[expose] public section

/-! # Compute the inner set and both binary rate fields of a split -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encIds up_time)
open CostLP.IntegerCut CostLP.IntegerCut.EK Marginal

abbrev encChoice := encProd encTrial (encProd encUnary (encProd encIds encIds))

def newRate (p : Rate) (t s : ℕ) : Rate :=
  let d := up s 1 4
  (p.1*d-2*up t 7 8*p.2,p.2*d)

def exclude (n : ℕ) (w : List ℕ) := (List.range n).map fun i => decide (i ∉ w)

variable (U : UniformProgram)

def choice (x : Trial) (i : ℕ) (u w : List ℕ) : Rate × List Bool :=
  let c := x.2.2.1.getD i default
  let r := newRate c.2.2 x.2.1 u.length
  (r,Dense.shrink U ((c.1.1,r),exclude c.1.1.1 w))

theorem newRate_time {X : Type} {enc : X ↪ List Bool} {p : X → Rate} {t s : X → ℕ}
    (hp : ComputableInPolyTime p enc encRate) (ht : ComputableInPolyTime t enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => newRate (p x) (t x) (s x)) enc encRate := by
  have d := unary_to_binary.comp ((up_time 1 4).comp hs)
  have a := unary_to_binary.comp ((up_time 7 8).comp ht)
  exact (binary_sub' (binary_mul' hp.fst' d)
    (binary_mul' (binary_mul' (const 2) a) hp.snd')).prod (binary_mul' hp.snd' d)

theorem exclude_time {X : Type} {enc : X ↪ List Bool} {n : X → ℕ} {w : X → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encIds) :
    ComputableInPolyTime (fun x => exclude (n x) (w x)) enc encBits :=
  mapToBitsWithInput (f := fun i j => decide (j ∉ w i)) (unary_range' hn)
    (ComputableInPolyTime.decide_not (decide_mem (hw.comp (fst _ _)) (snd _ _)))

theorem choice_time : ComputableInPolyTime (fun p => choice U p.1 p.2.1 p.2.2.1 p.2.2.2)
    encChoice (encProd encRate encBits) := by
  have h := id' (encIn := encChoice)
  have x := h.fst'
  have c := listGetDWithInput x.snd'.snd'.fst' h.snd'.fst' default
  have r := newRate_time c.snd'.snd' x.snd'.fst' h.snd'.snd'.fst'.length_list'
  have s := exclude_time c.fst'.fst'.fst' h.snd'.snd'.snd'
  exact r.prod ((Dense.shrink_time U).comp ((c.fst'.fst'.prod r).prod s))

theorem exclude_eq {d : ℕ} (w : Finset (Fin d)) :
    exclude d (Deletion.Round.ids w) = maskOf wᶜ := by
  simp only [exclude,tabulate_eq,Deletion.Round.mem_ids,maskOf,Finset.mem_compl]

theorem choice_eq {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    (p : Point) (l : Face.Trees)
    (A : Refined T) (v : Refined.Prices A) (i : Fin A.q) (u w : Finset (Fin ((A.site i).rank+1))) :
    let c := Site.chooseInner edmondsKarp (A.site i) (v.atSite i) t u w
    choice U (p,t,family A v,l) i.val (Deletion.Round.ids u) (Deletion.Round.ids w) =
      (rate c.1,maskOf c.2.1) := by
  simp only [choice,family,lookup,cell,Deletion.Round.ids_length]
  let r := newRate (rate (v.atSite i)) t u.card
  change (r,Dense.shrink U ((graph (A.site i).H,r.1,r.2),exclude ((A.site i).rank+1) (Deletion.Round.ids w))) = _
  rw [exclude_eq w,Dense.shrink_eq]
  rfl

end ThinTrees.Runtime.ExecSites
