module

public import ThinTrees.ExecSitesTraverse
public import ThinTrees.ExecSigningLap

@[expose] public section

/-! # Initial hierarchy from the rational average of the packing -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal CostLP.IntegerCut.EK

abbrev Input := Point × Face.Trees
abbrev encInput := encProd encPoint Face.encTrees

def average (x : Input) : Point :=
  (x.1.1,(ExecSigning.usage x.1.1 x.2).map fun r => r / (x.2.length:ℚ))

theorem average_time : ComputableInPolyTime average encInput encPoint := by
  have g := (fst encPoint Face.encTrees).fst'
  have s := snd encPoint Face.encTrees
  have ht := rat_natCast.comp (unary_to_binary.comp s.length_list')
  have hq := mapWith (rat_div' (snd encRat encRat) (fst _ _)) ht (ExecSigning.usage_time g s)
  exact g.prod hq

variable (U : UniformProgram)

def initial (x : Input) := (traverse U (average x)).map (leaf x.2.length)

theorem initial_time : ComputableInPolyTime (initial U) encInput encFamily := by
  unfold initial
  apply mapWithInput ((traverse_time U).comp average_time)
  exact leaf_time.comp ((fst encInput encPending).snd'.length_list'.prod (snd _ _))

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} (T : Pack G (real z) t)

theorem average_eq : average (point G z,Face.trees T) = point G (Refined.average T) := by
  simp only [average,point,ExecSigning.usage_eq,Face.trees_length,List.map_ofFn]
  rfl

theorem initial_eq (hn : 0 < n) (ht : 0 < t) :
    ∃ A : Refined T, ∃ v : Refined.Prices A, initial U (point G z,Face.trees T) = family A v := by
  obtain ⟨L,he⟩ := traverse_eq U G _ hn (Refined.origin T ht)
  refine ⟨Refined.ofNumbered T ht L,Refined.firstPrices T ht L,?_⟩
  rw [initial,average_eq,Face.trees_length,he]
  rfl

end ThinTrees.Runtime.ExecSites
