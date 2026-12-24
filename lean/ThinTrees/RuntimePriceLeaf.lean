module

public import ThinTrees.RuntimeLeaf
public import ThinTrees.RuntimePriceRead

@[expose] public section

/-! # Solving one capped spanning tree LP with forced zeros -/

namespace ThinTrees.Runtime.LeafLP
open Marginal CostLP DenseLP.Binary Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine)

def optimize (a : Input) := extract a.2.2.1.length (solve P (program a))

theorem optimize_time : ComputableInPolyTime (optimize P) encInput encAnswer :=
  extract_time (id' (encIn := encInput)).snd'.snd'.fst'.length_list' ((solve_time P).comp program_time)

theorem optimize_spec {n m : ℕ} (G : Graph n m) (Z : Label m) (x b c : QVector m)
    (hn : 0 < n) (hx : real x ∈ G.poly) (hz : ∀ i ∈ Z, real x i = 0)
    (hb : ∀ i, real x i ≤ real b i) :
    ∃ z p, optimize P (graph G,maskOf Z,List.ofFn b,List.ofFn c) =
        (List.ofFn z,List.ofFn p) ∧ Certificate (.leaf n G Z) b c z p := by
  let T := Table.leaf G Z
  have hproj : ∀ y, T.projects y ↔ y ∈ G.poly ∧ ∀ i ∈ Z, y i = 0 := fun y => by
    rw [Table.leaf_iff,spanning_iff hn]
  have hcompact : IsCompact {y | T.projects y} := by
    have he : {y | T.projects y} = G.poly ∩ ⋂ i ∈ Z, {y | y i = 0} := by
      ext y
      simp only [Set.mem_ofPred_eq,hproj,Set.mem_inter_iff,Set.mem_iInter]
    rw [he]
    exact G.poly_compact.inter_right (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)
  obtain ⟨is,js,hi,hi',hj,hj',h⟩ := program_spec G Z b c (order_bound hx)
  obtain ⟨z,p,he,hcert⟩ := extract_spec P T b c is js hi hi' hj hj' hcompact
    ⟨real x,(hproj _).mpr ⟨hx,hz⟩,hb⟩
  refine ⟨z,p,?_,(table_solution (.leaf n G Z) b c z p).mp hcert⟩
  simp only [optimize,List.length_ofFn,h]
  exact he

end ThinTrees.Runtime.LeafLP
