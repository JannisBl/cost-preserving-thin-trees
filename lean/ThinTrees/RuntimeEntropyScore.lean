module

public import ThinTrees.RuntimeEntropyPrincipal
public import ThinTrees.RuntimeCutMasks

@[expose] public section

/-! # Binary entropy queries and integer submodular minimization

The subset is represented by a bit mask in exactly the order used by
`EntropySFM.plan`. We first evaluate the rational expression and round
it to an integer. Only the minimizer sees the cardinality correction.
The final threshold test uses the uncorrected integer objective. -/

namespace ThinTrees.RuntimeEntropy
open RuntimeDet RuntimeSFM DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime

def squares (z : List ℚ) (u w : Word) : ℚ :=
  ((List.range z.length).map fun i =>
    if w.getD i false && u.getD i false then (z.getD i 0)^2 else 0).sum

def correction (w : Word) : ℤ :=
  2 * (Runtime.pop w : ℤ) * ((w.length : ℤ) - Runtime.pop w)

variable (P : DenseLP.Machine) (L : ℚ → ℚ → ℚ)

def score (A : Mat) (z : List ℚ) (u : Word) (h : ℚ) (w : Word) : ℤ :=
  round ((16 * L (principal P A w) h - squares z u w) / h)

def objective (A : Mat) (z : List ℚ) (u : Word) (h : ℚ) (w : Word) : ℤ :=
  score P L A z u h w + correction w

def minimize (A : Mat) (z : List ℚ) (u : Word) (h : ℚ) : Word :=
  numbered z.length (objective P L A z u h)

def query (A : Mat) (z : List ℚ) (u : Word) (ω : ℚ) : Bool × Word :=
  let h := ω / (16 * ((z.length : ℚ) + 1)^2)
  let w := minimize P L A z u h
  (decide (h * (score P L A z u h w : ℚ) < -2*h),w)

section Time
variable {X : Type} {enc : X ↪ List Bool} {A : X → Mat} {z : X → List ℚ}
  {u w : X → Word} {h ω : X → ℚ}
  {L : ℚ → ℚ → ℚ}
  (ht : ComputableInPolyTime (fun p : ℚ × ℚ => L p.1 p.2) (encProd encRat encRat) encRat)
  (ha : ComputableInPolyTime A enc encMat)
  (hz : ComputableInPolyTime z enc encVec)
  (hu : ComputableInPolyTime u enc encBits)
  (hh : ComputableInPolyTime h enc encRat)
  (hw : ComputableInPolyTime w enc encBits)

include hz hu hw in
theorem squares_time :
    ComputableInPolyTime (fun x => squares (z x) (u x) (w x)) enc encRat := by
  have hp := fst enc encUnary
  have hi := snd enc encUnary
  have hf := bool_and' (bitsGetDWithInput (hw.comp hp) hi false)
    (bitsGetDWithInput (hu.comp hp) hi false)
  unfold squares
  refine rat_sum.comp ?_
  apply listTabulate (length_list' hz)
  exact hf.ite (rat_pow' (listGetDWithInput (hz.comp hp) hi 0) (const 2)) (const 0)

include hw in
theorem correction_time :
    ComputableInPolyTime (fun x => correction (w x)) enc encIntBin := by
  have hp := intBin_natCast.comp (Runtime.pop_time.comp hw)
  exact intBin_mul' (intBin_mul' (const 2) hp)
    (intBin_sub' (intBin_natCast_unary.comp (length_bits.comp hw)) hp)

include ht ha hz hu
include hh hw in
theorem score_time :
    ComputableInPolyTime (fun x => score P L (A x) (z x) (u x) (h x) (w x)) enc encIntBin :=
  rat_round.comp (rat_div' (rat_sub' (rat_mul' (const 16)
    (ht.comp ((principal_time P ha hw).prod hh))) (squares_time hz hu hw)) hh)

include hh hw in
theorem objective_time :
    ComputableInPolyTime (fun x => objective P L (A x) (z x) (u x) (h x) (w x)) enc encIntBin :=
  intBin_add' (score_time P ht ha hz hu hh hw) (correction_time hw)

include hh in
theorem minimize_time :
    ComputableInPolyTime (fun x => minimize P L (A x) (z x) (u x) (h x)) enc encBits := by
  have hp := fst enc encBits
  exact numbered_time (f := fun x => objective P L (A x) (z x) (u x) (h x)) (length_list' hz)
    (objective_time P ht (ha.comp hp) (hz.comp hp) (hu.comp hp) (hh.comp hp) (snd _ _))

theorem query_time (hω : ComputableInPolyTime ω enc encRat) :
    ComputableInPolyTime (fun x => query P L (A x) (z x) (u x) (ω x)) enc
      (encProd encBool encBits) := by
  have hn := rat_natCast.comp (unary_to_binary.comp (length_list' hz))
  have he := rat_div' hω (rat_mul' (const 16) (rat_pow' (rat_add' hn (const 1)) (const 2)))
  have hm := minimize_time P ht ha hz hu he
  have hs := rat_intCast.comp (score_time P ht ha hz hu he hm)
  exact (rat_lt' (rat_mul' he hs) (rat_mul' (const (-2)) he)).prod hm

end Time

section Correctness
variable {E : Type} [Fintype E] [DecidableEq E]

noncomputable def data (z : E → ℚ) := List.ofFn fun i => z ((Fintype.equivFin E).symm i)

theorem squares_eq (z : E → ℚ) (U F : Finset E) :
    squares (data z) (code U) (code F) = ∑ i ∈ F ∩ U, (z i)^2 := by
  simp only [squares,data,code_eq,List.length_ofFn,Runtime.tabulate_eq,Runtime.lookup,
    List.sum_ofFn,Bool.and_eq_true,decide_eq_true_eq,← Finset.mem_inter]
  rw [(Fintype.equivFin E).symm.sum_comp (fun i => if i ∈ F ∩ U then z i ^ 2 else 0),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem correction_eq (F : Finset E) : correction (code F) = Optimization.correction F := by
  have hp : Runtime.pop (code F) = F.card := by
    rw [code]
    change Runtime.pop (Runtime.maskOf _) = _
    rw [Runtime.pop_mask]
    simp [EntropySFM.labels,Equiv.finsetCongr_symm,Equiv.finsetCongr_apply]
  rw [correction,hp,code_eq,List.length_ofFn,Optimization.correction]

variable {L : ℚ → ℚ → ℚ}
    (hl : ∀ q h, 0 < q → 0 < h → L q h = Optimization.approxLog q h)
    (K : Matrix (E × Bool) (E × Bool) ℚ) (hk : (Optimization.realMatrix K).PosSemidef)
    (z : E → ℚ) (U : Finset E) {h : ℚ} (hh : 0 < h)
include hl hk

include hh in
theorem score_eq (F : Finset E) :
    score P L (shifted K) (data z) (code U) h (code F) =
      Optimization.integerScore K z U h F := by
  rw [score,squares_eq,principal_eq P K hk,hl _ _ (Optimization.principal_pos K F hk) hh]
  rfl

include hh in
theorem objective_eq (F : Finset E) :
    objective P L (shifted K) (data z) (code U) h (code F) =
      Optimization.rounded (Optimization.integerScore K z U h) F := by
  rw [objective,score_eq P hl K hk z U hh,correction_eq]
  rfl

noncomputable def chosen (a : Finset E → ℤ) :=
  (EntropySFM.plan MoveSearch.SFM.minimize E).run (Optimization.rounded a)

include hh in
theorem minimize_eq :
    minimize P L (shifted K) (data z) (code U) h =
      code (chosen (Optimization.integerScore K z U h)) := by
  rw [minimize,data,List.length_ofFn]
  apply RuntimeSFM.plan_spec (g := Optimization.rounded (Optimization.integerScore K z U h))
  intro T
  simpa only [code,Equiv.symm_apply_apply,data] using
    objective_eq P hl K hk z U hh (EntropySFM.labels E T)

theorem query_eq {ω : ℚ} (hω : 0 < ω) :
    query P L (shifted K) (data z) (code U) ω =
      let h := ω / (16 * ((Fintype.card E : ℚ) + 1)^2)
      let a := Optimization.integerScore K z U h
      let F := chosen a
      (decide (h * (a F : ℚ) < -2*h),code F) := by
  have he : 0 < ω / (16 * ((Fintype.card E : ℚ) + 1)^2) := by positivity
  have hd : (data z).length = Fintype.card E := List.length_ofFn
  simp only [query,hd,minimize_eq P hl K hk z U he,score_eq P hl K hk z U he]

end Correctness
end ThinTrees.RuntimeEntropy
