module

public import ThinTrees.RuntimeProduct
public import ThinTrees.RuntimeCopies
public import ThinTrees.RuntimeAugment
public import ThinTrees.ProductPrepare

@[expose] public section

/-! # From a graph and a rational point to all explicit initial records

The local edge order is the increasing order of surviving global labels.
Each factor carries its quotient graph and the map back to the original
graph. The copies for all factors can then be generated directly. -/

namespace ThinTrees.Runtime.LayoutData
open Marginal FaceAlgorithm TightSearch CostLP
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Factor := GraphData × List ℕ
abbrev encFactor := encProd encGraphData (encList encNat)
abbrev encFactors := encList encFactor

def compact (t : Leaf) : Factor :=
  let l := Augmentation.edges (other t.2.2)
  ((t.1.1,l.map (fun i => t.1.2.getD i (0,0))), l.map id)

theorem compact_time : ComputableInPolyTime compact encLeaf encFactor := by
  have ht := id' (encIn := encLeaf)
  have hl := Augmentation.edges_time.comp (other_time.comp ht.snd'.snd')
  have h := mapWith (listGetDWithInput (fst (encList encEdge) encUnary) (snd _ _) (0,0))
    ht.fst'.snd' hl
  exact (ht.fst'.fst'.prod h).prod (unary_to_binary.map.comp hl)

variable {n m : ℕ}

def describe (L : Layout m) (j : L.Q) : Factor :=
  (graph (L.H j),List.ofFn fun e => (L.tag j e).val)

def records (L : Layout m) := List.ofFn fun i => describe L (L.key i)

lemma join_eq (L R : Layout m) : records (L.join R) = records L ++ records R := by
  unfold records
  simp only [Layout.join]
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have he : (finSumFinEquiv.symm.trans (Equiv.sumCongr L.key R.key)) (Fin.castAdd R.count i) =
        Sum.inl (L.key i) := by
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
      rfl
    exact congrArg (describe (L.join R)) he
  · apply congrArg List.ofFn
    funext i
    have he : (finSumFinEquiv.symm.trans (Equiv.sumCongr L.key R.key)) (Fin.natAdd L.count i) =
        Sum.inr (R.key i) := by
      rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
      rfl
    exact congrArg (describe (L.join R)) he

lemma compact_eq (G : Graph n m) (D Z : Label m) :
    [compact (graph G,maskOf D,maskOf Z)] = records (Layout.single G Zᶜ) := by
  have h : Augmentation.edges (other (maskOf Z)) =
      List.ofFn (fun i => (Zᶜ.orderEmbOfFin rfl i).val) := by
    rw [other_mask,Augmentation.edges_mask,← Finset.listMap_orderEmbOfFin_finRange Zᶜ rfl,
      List.map_map,← List.ofFn_eq_map]
    rfl
  rw [compact]
  simp only [h,graph,List.map_ofFn,Function.comp_def,lookup]
  simp only [records,Layout.single]
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

lemma compact_leaves (F : Formulation m) (D : Label m) :
    (leaves F D).map compact = records (Layout.extract F) := by
  induction F generalizing D with
  | leaf n G Z => exact compact_eq G D Z
  | split A L R il ir => rw [leaves,List.map_append,il,ir,Layout.extract,join_eq]

variable (U : IntegerCut.EK.UniformProgram)

def tables (p : Point) := (factors U p).map compact

theorem tables_time : ComputableInPolyTime (tables U) encPoint encFactors :=
  by
    have h := compact_time.map.comp (factors_time U)
    unfold tables
    dsimp only [Function.comp_def] at h
    with_reducible exact h

def localData {G : Graph (n+1) m} {z : QVector m} (P : Product G (real z)) :=
  List.ofFn fun i => (graph (P.H i),List.ofFn fun e => (P.label ⟨i,e⟩).val)

theorem tables_eq (G : Graph (n+1) m) (z : QVector m) (hz : real z ∈ G.poly) :
    tables U (point G z) = localData (FaceAlgorithm.prepare IntegerCut.edmondsKarp G z hz) := by
  have hb := built (oracle m) (Nat.succ_pos _) hz le_rfl
  rw [tables,factors_eq U G z (Nat.succ_pos _) hz,compact_leaves,← ((oracle m).traced hb).product]
  rfl

def material (p : Point) := (p.2,(tables U p).map Prod.snd)

def generate (p : Point) := Copies.prepare (material U p)

theorem generate_time : RunsInPolyTime encPoint (encList Copies.encKeys) (generate U) := by
  have hl := (ComputableInPolyTime.map (snd encGraphData (encList encNat))).comp (tables_time U)
  have h := Copies.prepare_time.comp ((snd encGraphData (encList encRat)).prod hl)
  apply runs_iff.mpr
  unfold generate material
  dsimp only [Function.comp_def] at h
  with_reducible exact h

theorem generate_eq (G : Graph (n+1) m) (z : QVector m) (hz : real z ∈ G.poly) :
    generate U (point G z) = Copies.prepare
      (Copies.inputs (FaceAlgorithm.prepare IntegerCut.edmondsKarp G z hz)) := by
  simp only [generate,material,tables_eq U G z hz,localData,List.map_ofFn]
  rfl

theorem explicit_copies (G : Graph (n+1) m) (z : QVector m) (hz : real z ∈ G.poly) :
    let P := FaceAlgorithm.prepare IntegerCut.edmondsKarp G z hz
    RunsInPolyTime encPoint (encList Copies.encKeys) (generate U) ∧
    (∀ i : Fin P.q, Copies.Represents ((generate U (point G z)).getD i.val [])
      (Finset.univ : Finset (PackingAlgorithm.Copies.Edge (Initial.cap P i)))) ∧
    (generate U (point G z)).flatten.length ≤ 2*m*n := by
  intro P
  rw [generate_eq U G z hz]
  exact ⟨generate_time U,(Copies.initial_records P hz).2⟩

end ThinTrees.Runtime.LayoutData
