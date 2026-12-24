module

public import ThinTrees.RuntimePriceBlocks
public import ThinTrees.RuntimePriceRead

@[expose] public section

/-! # Computing block prices in binary

The edge order stays fixed throughout restriction and contraction.
Map the optimizer over the factors, then add the returned vectors by
coordinate. In particular no accumulation loop relies on unit-cost
addition of arbitrarily large rationals. -/

namespace ThinTrees.Runtime.Blocks
open Marginal CostLP TightSearch DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Pair := List ℚ × List ℚ
abbrev Routine := LeafLP.Input → Pair
abbrev Query := Point × List ℚ
abbrev encQuery := encProd encPoint encVec

def filterVec (s : List Bool) (x : List ℚ) :=
  (List.range x.length).map fun i => if s.getD i false then x.getD i 0 else 0

def block (opt : Routine) (a : Pair) (t : Leaf) : Pair :=
  let zp := opt (t.1,t.2.2,filterVec t.2.1 a.1,a.2)
  (zp.1,filterVec t.2.1 zp.2)

def total (m : ℕ) (l : List (List ℚ)) :=
  (List.range m).map fun i => (l.map fun y => y.getD i 0).sum

def combine (opt : Routine) (a : Pair) (l : List Leaf) : Pair :=
  let vs := l.map (fun t => block opt a t)
  (total a.1.length (vs.map Prod.fst),total a.1.length (vs.map Prod.snd))

def prices (U : IntegerCut.EK.UniformProgram) (opt : Routine) (q : Query) : Pair :=
  combine opt (q.1.2.map (fun v => 2*v),q.2) (factors U q.1)

section
variable {α : Type} {enc : α ↪ List Bool} {s : α → List Bool} {x : α → List ℚ}
  {m : α → ℕ} {l : α → List (List ℚ)} {opt : Routine}

theorem filter_time (hs : ComputableInPolyTime s enc encBits)
    (hx : ComputableInPolyTime x enc encVec) :
    ComputableInPolyTime (fun a => filterVec (s a) (x a)) enc encVec := by
  have h := fst enc encUnary
  have i := snd enc encUnary
  unfold filterVec
  apply listTabulate hx.length_list'
  exact (bitsGetDWithInput (hs.comp h) i false).ite (listGetDWithInput (hx.comp h) i 0) (const 0)

theorem block_time (ht : ComputableInPolyTime opt LeafLP.encInput encAnswer) :
    ComputableInPolyTime (fun q : Pair × Leaf => block opt q.1 q.2)
      (encProd encAnswer encLeaf) encAnswer := by
  have hv := fst encAnswer encLeaf
  have hg := snd encAnswer encLeaf
  have hz := ht.comp (hg.fst'.prod (hg.snd'.snd'.prod
    ((filter_time hg.snd'.fst' hv.fst').prod hv.snd')))
  exact hz.fst'.prod (filter_time hg.snd'.fst' hz.snd')

theorem total_time (hm : ComputableInPolyTime m enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encVec)) :
    ComputableInPolyTime (fun a => total (m a) (l a)) enc encVec := by
  unfold total
  apply listTabulate hm
  refine rat_sum.comp ?_
  exact mapWith (listGetDWithInput (snd encUnary encVec) (fst encUnary encVec) 0)
    (snd enc encUnary) (hl.comp (fst enc encUnary))

theorem sum_time :
    ComputableInPolyTime (fun a : ℕ × List Pair =>
      (total a.1 (a.2.map Prod.fst),total a.1 (a.2.map Prod.snd)))
      (encProd encUnary (encList encAnswer)) encAnswer := by
  have hn := fst encUnary (encList encAnswer)
  have hv := snd encUnary (encList encAnswer)
  have hl := (ComputableInPolyTime.map (fst encVec encVec)).comp hv
  have hr := (ComputableInPolyTime.map (snd encVec encVec)).comp hv
  exact (total_time hn hl).prod (total_time hn hr)

theorem prices_time (U : IntegerCut.EK.UniformProgram)
    (ht : ComputableInPolyTime opt LeafLP.encInput encAnswer) :
    ComputableInPolyTime (prices U opt) encQuery encAnswer := by
  have hx := fst encPoint encVec
  have hb := (ComputableInPolyTime.map
    (rat_mul' (const 2) (id' (encIn := encRat)))).comp hx.snd'
  have hz := mapWith (block_time ht) (hb.prod (snd encPoint encVec)) ((factors_time U).comp hx)
  have h := sum_time.comp (hb.length_list'.prod hz)
  unfold prices combine
  dsimp only [Function.comp_def] at h
  with_reducible exact h

end

variable {m : ℕ} {opt : Routine} {a : Pair}

theorem filter_eq (D : Label m) (x : QVector m) :
    filterVec (maskOf D) (List.ofFn x) = List.ofFn (CostLP.restrict D x) := by
  simp only [filterVec,List.length_ofFn,tabulate_eq,mask_lookup,lookup,decide_eq_true_eq]
  rfl

theorem single (z : QVector m) : total m [List.ofFn z] = List.ofFn z := by
  simp [total,tabulate_eq]

theorem total_append (l r : List (List ℚ)) (z w : QVector m)
    (hl : total m l = List.ofFn z) (hr : total m r = List.ofFn w) :
    total m (l ++ r) = List.ofFn (z+w) := by
  simp only [total,tabulate_eq,List.map_append,List.sum_append] at *
  rw [List.ofFn_injective.eq_iff] at hl hr ⊢
  exact congrArg₂ (·+·) hl hr

theorem combine_append (l r : List Leaf) (z p w q : QVector m) (hm : a.1.length = m)
    (hl : combine opt a l = (List.ofFn z,List.ofFn p))
    (hr : combine opt a r = (List.ofFn w,List.ofFn q)) :
    combine opt a (l ++ r) = (List.ofFn (z+w),List.ofFn (p+q)) := by
  simp only [combine,hm,List.map_append,Prod.mk.injEq] at *
  exact ⟨total_append _ _ z w hl.1 hr.1,total_append _ _ p q hl.2 hr.2⟩

end ThinTrees.Runtime.Blocks
