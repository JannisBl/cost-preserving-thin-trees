module

public import ThinTrees.RuntimePrizeGrid
public import ThinTrees.ExecSitesBags

@[expose] public section

/-! # Recording every copy at an initial quotient

The list is ordered first by the original edge label, then by its
multiplicity index. The cap on multiplicity follows from the total
tree mass in the quotient and applies on malformed inputs as well. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset Decomposition
open Deletion (encIds)
open Deletion.Visit (Bags encBags)
open Deletion.Orient (Quotient encQuotient)

abbrev Pending := Point × Bags
abbrev encPending := encProd encPoint encBags
abbrev encItem := encProd encUnary encPending

def quotientOf (d : ℕ) (g : GraphData) : Quotient :=
  (d,g.2.map fun a => (min d a.1,min d a.2))

def labels (t : ℕ) (p : Pending) :=
  (List.range p.1.2.length).flatMap fun i =>
    List.replicate (min (t*p.2.length) ⌊(t:ℚ)*p.1.2.getD i 0⌋₊) i

def leaf (t : ℕ) (p : Pending) : Cell :=
  let l := labels t p
  let g := quotientOf p.2.length p.1.1
  (((g.1,l.map fun i => g.2.getD i (0,0)),p.2),l,(t,1))

section Time

theorem quotientOf_time {X : Type} {enc : X ↪ List Bool} {d : X → ℕ} {g : X → GraphData}
    (hd : ComputableInPolyTime d enc encUnary) (hg : ComputableInPolyTime g enc encGraphData) :
    ComputableInPolyTime (fun x => quotientOf (d x) (g x)) enc encQuotient := by
  have h := fst encUnary TightSearch.encEdge
  have a := snd encUnary TightSearch.encEdge
  exact hd.prod (mapWith ((binary_min_unary' h a.fst').prod (binary_min_unary' h a.snd')) hd hg.snd')

theorem labels_time :
    ComputableInPolyTime (fun p => labels p.1 p.2) encItem encIds := by
  have h := fst encItem encUnary
  have i := snd encItem encUnary
  have q := listGetDWithInput h.snd'.fst'.snd' i 0
  have u := rat_natCast.comp (unary_to_binary.comp h.fst')
  have n := PrizeSearch.floor_time.comp (rat_mul' u q)
  unfold labels
  apply flatMapWithInput (range.comp (snd encUnary encPending).fst'.snd'.length_list')
  exact replicate (binary_min_unary' (unary_mul' h.fst' h.snd'.snd'.length_list') n) i

theorem leaf_time : ComputableInPolyTime (fun p => leaf p.1 p.2) encItem encCell := by
  have h := id' (encIn := encItem)
  have p := h.snd'
  have g := quotientOf_time p.snd'.length_list' p.fst'.fst'
  have le := mapWith (listGetDWithInput (fst Deletion.encPairs encUnary) (snd _ _) (0,0))
    g.snd' labels_time
  exact ((g.fst'.prod le).prod p.snd').prod (labels_time.prod
    ((unary_to_binary.comp h.fst').prod (const 1)))

end Time

variable {n m d t : ℕ} {G : Graph (n+1) m} {H : Graph d m}
  {B : Site.Bags n d} {z : QVector m}

theorem quotientOf_graph (H : Graph d m) : quotientOf d (graph H) = graph H := by
  simp only [quotientOf,graph,List.map_ofFn,Function.comp_def]
  refine Prod.ext rfl (congrArg List.ofFn (funext fun i => ?_))
  exact Prod.ext (min_eq_right (H.src i).isLt.le) (min_eq_right (H.dst i).isLt.le)

theorem labels_eq (h : Site.Source t G B H (real z)) (hd : 2 ≤ d) :
    labels t (point H z,bags B) =
      List.ofFn (fun i => ((finSigmaFinEquiv (n := Site.copiesAt t z)).symm i).1.val) := by
  have hc (i : Fin m) : Site.copiesAt t z i ≤ t*d := by
    have hu : real z i ≤ d := (single_le_sum (f := real z) (fun e _ => H.nonneg h.poly e)
      (mem_univ i)).trans ((Graph.poly_mass (by omega) h.poly).le.trans (by linarith))
    have ha := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) t)
    rw [Site.scaled_count h] at ha
    exact_mod_cast ha
  have hl := ofFn_sigma (Site.copiesAt t z) (fun e => e.1.val)
  simp only [List.ofFn_const] at hl
  rw [← hl]
  simp only [labels,point,bags,List.flatMap_def,List.length_ofFn,tabulate_eq,lookup]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact congrArg (fun k => List.replicate k i.val) (min_eq_right (hc i))

def records {z : EdgeVec m} (L : Site.Numbered t G B H z) :=
  List.ofFn fun i => cell (L.family.P (L.index i)) (Site.DenseSearch.initial t)

theorem leaf_eq (h : Site.Source t G B H (real z)) (hd : 2 ≤ d)
    (hn : ¬ ∃ Y, Tight H (real z) Y) :
    [leaf t (point H z,bags B)] = records (Site.terminalRecords h hd hn) := by
  cases d with
  | zero => omega
  | succ d =>
    have hb : (bags B).length = d+1 := List.length_ofFn
    simp only [leaf,labels_eq h hd,hb,show (point H z).1 = graph H from rfl,
      quotientOf_graph]
    simp only [graph,List.map_ofFn,Function.comp_def,lookup,records,Site.terminalRecords]
    rw [List.ofFn_succ,List.ofFn_zero]
    rfl

theorem join_eq {Y : Finset (Fin d)} (h : Site.Source t G B H (real z))
    (D : Split Y) (hy : Tight H (real z) Y)
    (l : Site.Numbered t G (B.left D) (quotient H D.left) (real (CostLP.restrict (H.inside Y) z)))
    (r : Site.Numbered t G (B.right D) (quotient H D.right) (real (CostLP.restrict (H.inside Y)ᶜ z))) :
    records (Site.mergeSites h D hy l r) = records l ++ records r := by
  simp only [records,Site.mergeSites,List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have he : (finSumFinEquiv.symm.trans (Equiv.sumCongr l.index r.index))
        (Fin.castLE (Nat.le_add_right l.count r.count) i) = Sum.inl (l.index i) := by
      change (finSumFinEquiv.symm.trans (Equiv.sumCongr l.index r.index))
        (Fin.castAdd r.count i) = _
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
      rfl
    exact congrArg (fun a => cell (Sum.elim l.family.P r.family.P a) (Site.DenseSearch.initial t)) he
  · apply congrArg List.ofFn
    funext i
    have he : (finSumFinEquiv.symm.trans (Equiv.sumCongr l.index r.index))
        (Fin.natAdd l.count i) = Sum.inr (r.index i) := by
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
      rfl
    exact congrArg (fun a => cell (Sum.elim l.family.P r.family.P a) (Site.DenseSearch.initial t)) he

end ThinTrees.Runtime.ExecSites
