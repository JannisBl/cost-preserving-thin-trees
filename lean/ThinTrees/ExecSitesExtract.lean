module

public import ThinTrees.ExecSitesRecords

@[expose] public section

/-! # Restricting a labelled quotient in increasing record order -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encIds encPairs)
open Deletion.Orient (Quotient encQuotient)
open LayoutData (Factor encFactor)

abbrev Local := Quotient × List ℕ
abbrev encLocal := encProd encQuotient encIds

def extract (g : Quotient) (l : List ℕ) (u : List Bool) : Local :=
  let s := Augmentation.edges u
  ((g.1,s.map fun i => g.2.getD i (0,0)),s.map fun i => l.getD i 0)

def coded (c : Local) : Factor := c

section Time
variable {X : Type} {enc : X ↪ List Bool} {g : X → Quotient} {l : X → List ℕ} {u : X → List Bool}

theorem extract_time (hg : ComputableInPolyTime g enc encQuotient)
    (hl : ComputableInPolyTime l enc encIds) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun x => extract (g x) (l x) (u x)) enc encLocal := by
  have hs := Augmentation.edges_time.comp hu
  have he := mapWith (listGetDWithInput (fst encPairs encUnary) (snd _ _) (0,0)) hg.snd' hs
  have hb := mapWith (listGetDWithInput (fst encIds encUnary) (snd _ _) 0) hl hs
  exact (hg.fst'.prod he).prod hb

theorem coded_time : ComputableInPolyTime coded encLocal encFactor := by
  have h : ComputableInPolyTime id encIds (encList encNat) := by
    simpa [Function.comp_def] using unary_to_binary.map
  exact (Deletion.Orient.binary_time.comp (fst _ _)).prod (h.comp (snd _ _))

end Time

variable {d a m : ℕ} (H : Graph d a) (f : Fin a → Fin m) (S : Finset (Fin a))

theorem extract_eq :
    extract (graph H) (List.ofFn fun e => (f e).val) (maskOf S) =
      (graph (H.restrict (S.orderEmbOfFin rfl).toEmbedding),
        List.ofFn fun i => (f (S.orderEmbOfFin rfl i)).val) := by
  have h : Augmentation.edges (maskOf S) = List.ofFn (fun i => (S.orderEmbOfFin rfl i).val) := by
    rw [Augmentation.edges_mask,← Finset.listMap_orderEmbOfFin_finRange S rfl,
      List.map_map,← List.ofFn_eq_map]
    rfl
  simp only [extract,h,graph,List.map_ofFn,Function.comp_def,lookup]
  rfl

end ThinTrees.Runtime.ExecSites
