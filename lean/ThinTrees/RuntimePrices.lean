module

public import ThinTrees.RuntimePriceData
public import ThinTrees.RuntimePriceLeaf

@[expose] public section

/-! # From a binary graph, feasible point and signed costs to a capped optimum

Compute the tight-set decomposition, solve its independent spanning tree
blocks and return exactly one rational primal edge vector and one rational
price vector. Their joint certificate compares with every real point
of the minimal face, including points that violate the caps. -/

namespace ThinTrees.Runtime.Blocks
open Marginal CostLP TightSearch DenseLP.Binary Decomposition Finset

variable (P : DenseLP.Machine) {n m : ℕ}

theorem combine_spec (F : Formulation m) (D : Label m) (x c : QVector m)
    (hx : F.projects (mask D (real x))) (hn : ∀ i, 0 ≤ real x i) :
    ∃ z p, combine (LeafLP.optimize P) (List.ofFn (cap x),List.ofFn c) (leaves F D) =
        (List.ofFn z,List.ofFn p) ∧ Valid F D (cap x) c z p := by
  induction F generalizing D with
  | leaf n G Z =>
    rw [Formulation.projects] at hx
    have hpos : 0 < n := by
      by_contra! he
      have hsum := sum_nonneg (s := univ) (fun i _ => mask_nonneg D hn i)
      rw [hx.1.1,Nat.eq_zero_of_le_zero he] at hsum
      norm_num at hsum
    rw [← restrict_real] at hx
    have hcap (i) : real (CostLP.restrict D x) i ≤ real (CostLP.restrict D (cap x)) i := by
      rw [restrict_real,restrict_real,mask,mask,cap_real]
      split
      · linarith only [hn i]
      exact le_rfl
    obtain ⟨z,p,h,hcert⟩ := LeafLP.optimize_spec P G Z _ _ c hpos
      ((spanning_iff hpos).mp hx.1) hx.2 hcap
    refine ⟨z,CostLP.restrict D p,?_,leaf hpos hcert⟩
    simp only [combine,leaves,List.map_cons,List.map_nil,block,filter_eq,h,List.length_ofFn,single]
  | split A L R il ir =>
    rw [Formulation.projects,twice,twice] at hx
    obtain ⟨z,p,hl,vl⟩ := il (D ∩ A) hx.1
    obtain ⟨w,q,hr,vr⟩ := ir (D ∩ Aᶜ) hx.2
    rw [leaves]
    exact ⟨z+w,p+q,combine_append _ _ z p w q (by simp) hl hr,join vl vr⟩

variable (U : IntegerCut.EK.UniformProgram)

def compute := prices U (LeafLP.optimize P)

theorem compute_time : RunsInPolyTime encQuery encAnswer (compute P U) :=
  runs_iff.mpr (prices_time U (LeafLP.optimize_time P))

theorem compute_spec (G : Graph n m) (x c : QVector m) (hn : 0 < n) (hx : real x ∈ G.poly) :
    ∃ z p, compute P U (point G x,List.ofFn c) = (List.ofFn z,List.ofFn p) ∧
      Certificate ((oracle m).build n G x).1 (cap x) c z p := by
  have hm := (built (oracle m) hn hx le_rfl).formulation
  have he : mask univ (real x) = real x := by ext; simp [mask]
  obtain ⟨z,p,h,hv⟩ := combine_spec P _ univ x c (by rw [he]; exact hm.all _ (G.mem_face hx))
    (G.nonneg hx)
  refine ⟨z,p,?_,finish hv⟩
  simp only [compute,prices,factors_eq U G x hn hx]
  change combine _ ((List.ofFn x).map _,List.ofFn c) _ = _
  rw [List.map_ofFn]
  exact h

end ThinTrees.Runtime.Blocks
