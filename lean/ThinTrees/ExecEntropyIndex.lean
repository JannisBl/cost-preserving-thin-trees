module

public import ThinTrees.RuntimeEntropyDynamic

@[expose] public section

/-! # Integer entropy queries in a supplied order

Use the same permutation for the integer minimizer, the free mask,
the coordinates of the score vector, and both endpoint blocks of the
Gram matrix. This also covers active subsets that are proper subsets
of the original edge set. -/

namespace ThinTrees.RuntimeEntropy.Ordered
open RuntimeSFM Matrix
open RuntimeEllipsoid (label)
open ChartOrder (Index)
open MoveSearch Midpoint.Program

variable {E : Type} [Fintype E] (o : Index E)

def labels : Subsets (Fintype.card E) ≃ Finset E := o.symm.finsetCongr

def minimum (f : Finset E → ℤ) : Finset E :=
  labels o ((EntropySFM.numbered SFM.minimize (Fintype.card E)).run (f ∘ labels o))

theorem optimal [DecidableEq E] : Minimizer E (minimum o) := by
  intro f hf X
  let g := f ∘ labels o
  have hg : Submodular g := by
    intro S T
    simpa only [g,Function.comp_apply,labels,Equiv.finsetCongr_apply,Finset.map_union,
      Finset.map_inter] using hf (labels o S) (labels o T)
  obtain ⟨Y,rfl⟩ := (labels o).surjective X
  rw [minimum,EntropySFM.numbered,Plan.run_bind]
  exact (SFM.minimizes _ _).correct g hg (EntropySFM.range_bound g hg) Y

variable [DecidableEq E]

noncomputable def endpoints : List (E × Bool) :=
  (List.ofFn fun i => (o.symm i,false)) ++
  (List.ofFn fun i => (o.symm i,true))

noncomputable def shifted (K : Matrix (E × Bool) (E × Bool) ℚ) :=
  entries (endpoints o) (1 + K)

noncomputable def code (F : Finset E) : Word := label ((labels o).symm F)

theorem code_eq (F : Finset E) :
    code o F = List.ofFn fun i => decide (o.symm i ∈ F) := by
  rw [code,label]
  refine congrArg List.ofFn (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,labels,Equiv.finsetCongr_symm,
    Equiv.finsetCongr_apply,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · exact fun h => ⟨_,h, by simp⟩

omit [DecidableEq E] in
theorem endpoints_nodup : (endpoints o).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr ?_,List.nodup_ofFn.mpr ?_,?_⟩
  · exact fun _ _ h => o.symm.injective (congrArg Prod.fst h)
  · exact fun _ _ h => o.symm.injective (congrArg Prod.fst h)
  · simp [List.mem_ofFn]

omit [DecidableEq E] in
theorem endpoints_mem (i : E × Bool) : i ∈ endpoints o := by
  rcases i with ⟨a,b⟩
  cases b <;> simp [endpoints,List.mem_ofFn] <;> exact o.symm.surjective a

theorem compress_eq (K : Matrix (E × Bool) (E × Bool) ℚ) (F : Finset E) :
    compress (shifted o K) (code o F) =
      entries ((endpoints o).filter (fun i => decide (i.1 ∈ F))) (1 + K) := by
  have h : code o F ++ code o F = (endpoints o).map (fun i => decide (i.1 ∈ F)) := by
    simp only [code_eq,endpoints,List.map_append,List.map_ofFn,Function.comp_def]
  simp only [compress,shifted,entries,h,select_map,List.map_map,Function.comp_def]

theorem principal_eq (P : DenseLP.Machine) (K : Matrix (E × Bool) (E × Bool) ℚ)
    (hk : (Optimization.realMatrix K).PosSemidef) (F : Finset E) :
    principal P (shifted o K) (code o F) = Optimization.principal K F := by
  have hc : (1 + K).map (fun q => (q : ℝ)) = 1 + Optimization.realMatrix K := by
    ext i j
    simp [Optimization.realMatrix,Matrix.one_apply]
    split <;> simp
  have hp : ((1 + K).map (fun q => (q : ℝ))).PosDef :=
    hc.symm ▸ Matrix.PosDef.one.add_posSemidef hk
  rw [principal,compress_eq]
  exact entries_det P (1+K) hp (F ×ˢ Finset.univ) _ ((endpoints_nodup o).filter _)
    (fun i => by simp [endpoints_mem o])

noncomputable def data (z : E → ℚ) := List.ofFn fun i => z (o.symm i)

theorem squares_eq (z : E → ℚ) (U F : Finset E) :
    squares (data o z) (code o U) (code o F) = ∑ i ∈ F ∩ U, (z i)^2 := by
  simp only [squares,data,code_eq,List.length_ofFn,Runtime.tabulate_eq,Runtime.lookup,
    List.sum_ofFn,Bool.and_eq_true,decide_eq_true_eq,← Finset.mem_inter]
  rw [o.symm.sum_comp (fun i => if i ∈ F ∩ U then z i ^ 2 else 0),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem correction_eq (F : Finset E) : correction (code o F) = Optimization.correction F := by
  have hp : Runtime.pop (code o F) = F.card := by
    rw [code]
    change Runtime.pop (Runtime.maskOf _) = _
    rw [Runtime.pop_mask]
    simp [labels,Equiv.finsetCongr_symm,Equiv.finsetCongr_apply]
  rw [correction,hp,code_eq,List.length_ofFn,Optimization.correction]

variable (P : DenseLP.Machine) {L : ℚ → ℚ → ℚ}
    (hl : ∀ q h, 0 < q → 0 < h → L q h = Optimization.approxLog q h)
    (K : Matrix (E × Bool) (E × Bool) ℚ) (hk : (Optimization.realMatrix K).PosSemidef)
    (z : E → ℚ) (U : Finset E) {h : ℚ} (hh : 0 < h)
include hl hk

include hh in
theorem score_eq (F : Finset E) :
    score P L (shifted o K) (data o z) (code o U) h (code o F) =
      Optimization.integerScore K z U h F := by
  rw [score,squares_eq,principal_eq o P K hk,hl _ _ (Optimization.principal_pos K F hk) hh]
  rfl

include hh in
theorem objective_eq (F : Finset E) :
    objective P L (shifted o K) (data o z) (code o U) h (code o F) =
      Optimization.rounded (Optimization.integerScore K z U h) F := by
  rw [objective,score_eq o P hl K hk z U hh,correction_eq]
  rfl

noncomputable def chosen (a : Finset E → ℤ) :=
  minimum o (Optimization.rounded a)

include hh in
theorem minimize_eq :
    minimize P L (shifted o K) (data o z) (code o U) h =
      code o (chosen o (Optimization.integerScore K z U h)) := by
  rw [minimize,data,List.length_ofFn]
  simp only [code,chosen,minimum,Equiv.symm_apply_apply]
  apply RuntimeSFM.numbered_spec
  intro T
  simpa only [code,Equiv.symm_apply_apply,data,Function.comp_apply] using
    objective_eq o P hl K hk z U hh (labels o T)

theorem query_eq {ω : ℚ} (hω : 0 < ω) :
    query P L (shifted o K) (data o z) (code o U) ω =
      let h := ω / (16 * ((Fintype.card E : ℚ) + 1)^2)
      let a := Optimization.integerScore K z U h
      let F := chosen o a
      (decide (h * (a F : ℚ) < -2*h),code o F) := by
  have he : 0 < ω / (16 * ((Fintype.card E : ℚ) + 1)^2) := by positivity
  have hd : (data o z).length = Fintype.card E := List.length_ofFn
  simp only [query,hd,minimize_eq o P hl K hk z U he,score_eq o P hl K hk z U he]

end ThinTrees.RuntimeEntropy.Ordered
