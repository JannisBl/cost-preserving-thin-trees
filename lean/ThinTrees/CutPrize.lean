module

public import ThinTrees.CutPacking
public import OAI.Combinatorics.ThinTrees.Encoding.AlgorithmicMain
public import ThinTrees.ExecGeneral
public import ThinTrees.ExecOracleCost
public import ThinTrees.RealPrize
public import ThinTrees.ExecSupplied
public import specialized_le_solomon.Main
public import OAI.Optimization.LinearProgramming.Optimization

@[expose] public section

/-! # The single-vector prize algorithm of Theorem 1.4 -/

namespace ThinTrees
open Filter Topology Density

variable {n m : ℕ} {B : Set (Finset (Fin m))} {x : EdgeVec m}

theorem independencePoly_nonneg (hx : x ∈ independencePoly B) : ∀ i, 0 ≤ x i := by
  refine convexHull_min (t := Set.Ici (0 : EdgeVec m)) ?_ (convex_Ici (𝕜 := ℝ) _) hx
  rintro _ ⟨I,_,rfl⟩ i
  simp [incidence]
  split <;> norm_num

/-- The projections fix one and preserve sums. In particular, cuts of
mass exactly one stay tight throughout the approximation. -/
theorem Graph.UnitCuts.approx {G : Graph n m} (hc : G.UnitCuts x) (P : Projection) :
    ∀ᶠ j in atTop, G.UnitCuts (P.approx x j) := by
  unfold UnitCuts
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs => ?_
  simpa only [mass, Projection.approx, map_sub, map_sum, P.one, Rat.cast_sub,
    Rat.cast_sum, Rat.cast_one, sub_nonneg] using P.nonneg (sub_nonneg.mpr (hc s hs))

theorem cut_prize_limit {K : ℝ}
    (hr : ∀ η : ℚ, 0 < η → η < 1 → ∀ {n m : ℕ}, 0 < n →
      ∀ (G : Graph n m) (x : EdgeVec m), RationalPoint x → G.UnitCuts x →
      ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B → x ∈ independencePoly B →
      ∀ p : EdgeVec m, RationalPoint p → (∀ e, 0 ≤ p e) →
        ∃ I ∈ independentSets B, (1-(η:ℝ))*cost p x ≤ cost p (incidence I) ∧
          G.Thin (K/(η:ℝ)^20) x I) :
    ∀ η : ℝ, 0 < η → η < 1 → ∀ {n m : ℕ}, 0 < n →
      ∀ (G : Graph n m) (x : EdgeVec m), G.UnitCuts x →
      ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B → x ∈ independencePoly B →
      ∀ p : EdgeVec m, (∀ e, 0 ≤ p e) →
        ∃ I ∈ independentSets B, (1-η)*cost p x ≤ cost p (incidence I) ∧
          G.Thin (K/η^20) x I := by
  intro η he hu n m hn G x hc B hb hex hi p hp
  obtain ⟨P⟩ := exists_projection
  have hpn : ∀ᶠ j in atTop, ∀ i, 0 ≤ P.approx p j i :=
    eventually_all.mpr fun i => P.nonneg (hp i)
  have solve : ∀ᶠ j in atTop, ∃ I ∈ independentSets B,
      (1-(P.f j η : ℝ))*cost (P.approx p j) (P.approx x j) ≤ cost (P.approx p j) (incidence I) ∧
        G.Thin (K/(P.f j η : ℝ)^20) (P.approx x j) I := by
    filter_upwards [hc.approx P, P.mem_hull hi, hpn, (P.lim η).eventually_const_lt he,
      (P.lim η).eventually_lt_const hu] with j hc' hi' hp' he' hu'
    exact hr _ (by exact_mod_cast he') (by exact_mod_cast hu') hn G _ (P.rational _ _)
      hc' B hb hex hi' _ (P.rational _ _) hp'
  obtain ⟨I,hI⟩ := frequently_exists.mp solve.frequently
  refine ⟨I,hI.exists.choose_spec.1,?_,?_⟩
  · have hpx : Tendsto (fun j => cost (P.approx p j) (P.approx x j)) atTop (𝓝 (cost p x)) :=
      tendsto_finsetSum _ fun i _ => (P.lim (p i)).mul (P.lim (x i))
    have hpI : Tendsto (fun j => cost (P.approx p j) (incidence I)) atTop (𝓝 (cost p (incidence I))) :=
      tendsto_finsetSum _ fun i _ => (P.lim (p i)).mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto_of_frequently
      ((tendsto_const_nhds.sub (P.lim η)).mul hpx) hpI (hI.mono fun _ h => h.2.1)
  intro s hs
  have hm : Tendsto (fun j => mass G s (P.approx x j)) atTop (𝓝 (mass G s x)) :=
    tendsto_finsetSum _ fun i _ => P.lim (x i)
  exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    ((tendsto_const_nhds.div ((P.lim η).pow 20) (by positivity)).mul hm)
    (hI.mono fun _ h => h.2.2 s hs)

end ThinTrees

namespace ThinTrees.Runtime.ExecSearch
open Marginal PrizeAlgorithm ExecOracle

theorem solve_unit {inc : Increment} {C : ℝ} {Λ n m : ℕ} {A : ∀ m, Half m Λ}
    {G : Graph (n+1) m} {x p : QVector m} {η : ℚ} {k : ℕ} {B : Set (Label m)} {o : Test} {T : Label m}
    (hi : Implements A inc) (hC : 0 < C) (hΛ : 1 ≤ Λ)
    (hx : G.UnitCuts (real x)) (hnn : ∀ i, 0 ≤ real x i)
    (hT : T ∈ G.trees) (hthin : G.Thin C (real x) T)
    (ht : MoveSearch.Correct B (fun I => o (maskOf I))) (hb : B.Nonempty) (hex : HasExchange B)
    (hind : real x ∈ independencePoly B) (hp : ∀ i, 0 ≤ real p i)
    (he : 0 < η) (hu : η < 1) (hk : η⁻¹ ≤ (k:ℚ)) :
    ∃ I ∈ independentSets B, solve inc o (((point G x,List.ofFn p),η,k),maskOf T) = maskOf I ∧
      (1-(η:ℝ))*cost (real p) (real x) ≤ cost (real p) (incidence I) ∧
      G.Thin (constant C Λ / (η:ℝ)^20) (real x) I := by
  obtain ⟨_,hI,hp',hc⟩ := (A m).solve_spec_with_tree (by omega) hC hΛ hx hT.1 hthin
    ht hb hex hnn (fun _ => le_rfl) hind hp (η := η) (by exact_mod_cast he) (by exact_mod_cast hu)
  exact ⟨_,hI,solve_eq hi (walk_spec G (by omega) hT.1).1 he hk x p o,hp',hc⟩

end ThinTrees.Runtime.ExecSearch

namespace ThinTrees.Runtime.CutPrize
open Marginal PrizeAlgorithm Turing.MultiTapeTM ComputableInPolyTime
open ExecSearch (Job encJob)
open ExecOracle (Test)

def width (u : Job) := u.1.2.length

theorem input_length {n m : ℕ} (G : Graph n m) (x p : QVector m) (η : ℚ) :
    (encJob ((point G x,List.ofFn p),η,⌈η⁻¹⌉₊)).length =
      8 * (encGraphData (graph G)).length + 4 * (DenseLP.Binary.encVec (List.ofFn x)).length +
      2 * (DenseLP.Binary.encVec (List.ofFn p)).length + 2 * (encRat η).length + ⌈η⁻¹⌉₊ + 8 := by
  simp only [encJob,RuntimeMarginal.encSignedInput,point,encPoint,DenseLP.Binary.encVec,
    length_encProd,encUnary_apply,List.length_replicate]
  omega

def Specification (K : ℝ) (a : Test → Job → List Bool) : Prop :=
  ∀ {n m} (G : Graph (n+1) m) (x p : QVector m) (η : ℚ)
    (B : Set (Label m)) (o : Test), G.UnitCuts (real x) →
    MoveSearch.Correct B (fun I => o (maskOf I)) → B.Nonempty → HasExchange B →
    real x ∈ independencePoly B → (∀ i, 0 ≤ real p i) → 0 < η → η < 1 →
    ∃ I ∈ independentSets B, a o ((point G x,List.ofFn p),η,⌈η⁻¹⌉₊) = maskOf I ∧
      (1-(η:ℝ))*cost (real p) (real x) ≤ cost (real p) (incidence I) ∧
      G.Thin (K / (η:ℝ)^20) (real x) I

/-- The zero-cost case of OpenAI's Corollary 7.1. A single call to the
strong thin tree algorithm suffices because every tree has zero cost. -/
theorem zero_cost :
    ∃ (C : ℝ) (f : Point → List Bool), 0 < C ∧ RunsInPolyTime encPoint encBits f ∧
      ∀ {n m} {G : Graph (n+1) m} {x : QVector m}, (∀ i, 0 ≤ real x i) →
        G.UnitCuts (real x) → ∃ T ∈ G.trees, f (point G x) = maskOf T ∧
          (∀ e ∈ T, 0 < real x e) ∧ G.Thin C (real x) T := by
  obtain ⟨C,g,hC,ht,hg⟩ := StrongMachine.obtain_machine
    OAI.AlgorithmicThinTrees.algorithmic_strong_thin_trees
  refine ⟨2*C,CutPacking.reference g,by positivity,CutPacking.reference_time ht,?_⟩
  intro n m G x hnn hx
  obtain ⟨T,hT,heq,hs⟩ := CutPacking.reference_spec hC hg hnn hx
  exact ⟨T,hT,heq,CutPacking.reference_support hnn heq,hs⟩

variable (M : DenseLP.Machine) {f : Point → List Bool}

def run (f : Point → List Bool) (o : Test) (q : Job) :=
  ExecSearch.solve (ExecPrize.increment M) (ExecOracle.check (width q) o) (q,f q.1.1)

theorem costed (ht : RunsInPolyTime encPoint encBits f) :
    ExecOracle.Costed (run M f) encJob encBits width := by
  have h := id' (encIn := encJob)
  have hw : ComputableInPolyTime width encJob encUnary := h.fst'.snd'.length_list'
  have hr := (ExecSearch.solve_time (ExecPrize.increment_time M)).pre
    (h.prod ((runs_iff.mp ht).comp h.fst'.fst'))
  exact hr.total hw

theorem correct {C : ℝ} {Λ : ℕ} {A : ∀ m, Half m Λ}
    (hf : ∀ {n m} {G : Graph (n+1) m} {x : QVector m}, (∀ i, 0 ≤ real x i) →
      G.UnitCuts (real x) → ∃ T ∈ G.trees, f (point G x) = maskOf T ∧
        (∀ e ∈ T, 0 < real x e) ∧ G.Thin C (real x) T)
    (hC : 0 < C) (hi : ExecSearch.Implements A (ExecPrize.increment M)) (hΛ : 1 ≤ Λ) :
    Specification (constant C Λ) (run M f) := by
  intro n m G x p η B o hx ho hb hex hind hp he hu
  have hnn := independencePoly_nonneg hind
  obtain ⟨T,hT,heq,_,hthin⟩ := hf hnn hx
  have hw : width ((point G x,List.ofFn p),η,⌈η⁻¹⌉₊) = m := List.length_ofFn
  unfold run
  simp only [hw,heq]
  apply ExecSearch.solve_unit hi hC hΛ hx hnn hT hthin _ hb hex hind hp he hu
    (Nat.le_ceil _)
  simpa only [ExecOracle.check_mask] using ho

def Guarantee (K : ℝ) : Prop :=
    ∀ η : ℝ, 0 < η → η < 1 → ∀ {n m : ℕ}, 0 < n →
      ∀ (G : Graph n m) (x : EdgeVec m), G.UnitCuts x →
      ∀ B : Set (Finset (Fin m)), B.Nonempty → HasExchange B → x ∈ independencePoly B →
      ∀ p : EdgeVec m, (∀ e, 0 ≤ p e) →
        ∃ I ∈ independentSets B, (1-η)*cost p x ≤ cost p (incidence I) ∧
          G.Thin (K/η^20) x I

theorem real_result {K : ℝ} {a : Test → Job → List Bool} (h : Specification K a) :
    Guarantee K := by
  classical
  apply cut_prize_limit
  intro η he hu n m hn G x rx hx B hb hex hi p rp hp
  obtain ⟨u,rfl⟩ := rx.vector
  obtain ⟨w,rfl⟩ := rp.vector
  cases n with
  | zero => omega
  | succ n =>
    let read (a : List Bool) := Finset.univ.filter (fun i : Fin m => a.getD i.val false)
    have eq (I : Label m) : read (maskOf I) = I := by
      ext i
      simp only [read,Finset.mem_filter,Finset.mem_univ,true_and,mask_lookup,decide_eq_true_eq]
    let o (a : List Bool) := decide (read a ∈ independentSets B)
    have ho : MoveSearch.Correct B (fun I => o (maskOf I)) := by
      intro I
      simp only [o,eq,decide_eq_true_eq]
    obtain ⟨I,hI,_,hw,ht⟩ := h G u w η B o hx ho hb hex hi hp he hu
    exact ⟨I,hI,hw,ht⟩

end ThinTrees.Runtime.CutPrize

namespace ThinTrees
open Turing.MultiTapeTM ThinTrees.Runtime

/-- Theorem 1.4, including the total oracle runtime, independently of Theorem 1.3. -/
theorem deterministic_prize :
    ∃ (K : ℝ) (a : ExecOracle.Test → ExecSearch.Job → List Bool),
      0 < K ∧ CutPrize.Specification K a ∧
      ExecOracle.Costed a ExecSearch.encJob encBits CutPrize.width ∧ CutPrize.Guarantee K := by
  obtain ⟨C,f,hC,ht,hf⟩ := CutPrize.zero_cost
  obtain ⟨P⟩ := DenseLP.machine_of_optimization
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  obtain ⟨Λ,hΛ,hA⟩ := ExecAdaptive.supplied P LS.lightSpanner
  choose A _ hplan using hA
  have hs : CutPrize.Specification (PrizeAlgorithm.constant C Λ) (CutPrize.run P f) :=
    CutPrize.correct P hf hC (ExecPrize.implements P A hplan) hΛ
  exact ⟨PrizeAlgorithm.constant C Λ,_,PrizeAlgorithm.constant_pos hC Λ,
    hs,CutPrize.costed P ht,CutPrize.real_result hs⟩

/-- Theorem 1.4 for real inputs at the same constant as the rational algorithm. -/
theorem prize_preserving : ∃ K : ℝ, 0 < K ∧ CutPrize.Guarantee K := by
  obtain ⟨K,_,hK,_,_,hp⟩ := deterministic_prize
  exact ⟨K,hK,hp⟩

end ThinTrees
