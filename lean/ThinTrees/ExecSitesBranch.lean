module

public import ThinTrees.ExecSitesShrink

@[expose] public section

/-! # Construct both quotients in inner, outer order -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Decomposition PackingAlgorithm CostLP
open Site.DenseSearch

def dummy (g : GraphData) : Point := (g,List.replicate g.2.length 0)

def part (b : Bool) (N t : ℕ) (c : Cell) (r : Rate) (s : List Bool) :=
  let p := dummy c.1.1
  let a := merge b N c.1.2 s
  let q := quotientOf (number b s) (TightSearch.child b p s).1
  let e := TightSearch.edges p s
  sparse t r q c.2.1 a (if b then e else TightSearch.other e)

def fork (N t : ℕ) (c : Cell) (r : Rate) (s : List Bool) :=
  [part true N t c r s,part false N t c c.2.2 s]

section Time
variable {X : Type} {enc : X ↪ List Bool} {N t : X → ℕ} {r : X → Rate}
  {c : X → Cell} {s : X → List Bool}

theorem dummy_time : ComputableInPolyTime dummy encGraphData encPoint :=
  id'.prod (replicate (id' (encIn := encGraphData)).snd'.length_list' (const 0))

theorem part_time (b : Bool) (hn : ComputableInPolyTime N enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hc : ComputableInPolyTime c enc encCell) (hr : ComputableInPolyTime r enc encRate)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => part b (N x) (t x) (c x) (r x) (s x)) enc encCell := by
  have hp := dummy_time.comp (Deletion.Orient.binary_time.comp hc.fst'.fst')
  have ha := merge_time b hn hc.fst'.snd' hs
  have hq := quotientOf_time ((number_time b).comp hs)
    ((TightSearch.child_time b).comp (hp.prod hs)).fst'
  have he := TightSearch.edges_time.comp (hp.prod hs)
  apply sparse_time ht hr hq hc.snd'.fst' ha
  cases b
  · exact TightSearch.other_time.comp he
  · exact he

theorem fork_time (hn : ComputableInPolyTime N enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hc : ComputableInPolyTime c enc encCell) (hr : ComputableInPolyTime r enc encRate)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => fork (N x) (t x) (c x) (r x) (s x)) enc encFamily :=
  cons' (part_time true hn ht hc hr hs)
    (cons' (part_time false hn ht hc hc.snd'.snd' hs) (const []))

end Time

variable {n m t K : ℕ} {G : Graph (n+1) m} {P : Site n m} {p : Price}
    {U W : Finset (Fin (P.rank+1))}

lemma dummy_graph {d a : ℕ} (H : Graph d a) : dummy (graph H) = point H 0 := by
  simp [dummy,graph,point]
  exact (List.ofFn_const a (0:ℚ)).symm

theorem parts_eq (Y : Finset (Fin (P.rank+1))) (hy : Y.Nonempty) (r : Price) (t : ℕ) :
    let D := numbering Y hy
    let l := List.ofFn fun i => (P.label i).val
    fork (n+1) t (cell P p) (rate r) (maskOf Y) =
      [sparse t (rate r) (graph (quotient P.H D.left)) l
          (bags (P.bags.left D)) (maskOf (P.H.inside Y)),
       sparse t (rate p) (graph (quotient P.H D.right)) l
          (bags (P.bags.right D)) (maskOf (P.H.inside Y)ᶜ)] := by
  have he : Deletion.Visit.bags P = bags P.bags := rfl
  simp only [fork,part,cell,he,dummy_graph,merge_left P.bags hy,merge_right P.bags hy,
    number_left,number_right,TightSearch.child_left Y hy,TightSearch.child_right Y hy,
    TightSearch.edges_point,TightSearch.other_mask,ite_true,Bool.false_eq_true,ite_false]
  simp only [point,quotientOf_graph]

set_option maxHeartbeats 500000 in
theorem fork_eq (D : IntegerCut.Solver) (o : Optimizer P.ne t 1 K) (ho : o.partition = none)
    (hc : P.Compatible G) (hr : ∃ q, Tracks p n t P.rank q ∧ P.Strength q)
    (ht : P.Test t (tau t) U W) (htp : 0 < t) (hlarge : 200 * (tau t:ℝ) ≤ t) :
    let c := Site.chooseInner D P p t U W
    let f := Site.DenseSearch.branch D o p hc hr ht htp hlarge
    fork (n+1) t (cell P p) (rate c.1) (maskOf c.2.1) =
      [cell f.left f.inner,cell f.right f.outer] := by
  intro c f
  have hh := ht.choose_integer D (exact_rate hr).1 (exact_rate hr).2 htp hlarge
  have hy : c.2.1.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hh.1.two)
  rw [parts_eq c.2.1 hy]
  simp only [f,Site.DenseSearch.branch]
  congr 1
  · exact sparse_eq o ho _ _ _ _ _ _ _ _ _ _ _
  apply congrArg (fun e => [e])
  exact sparse_eq o ho _ _ _ _ _ _ _ _ _ _ _

end ThinTrees.Runtime.ExecSites
