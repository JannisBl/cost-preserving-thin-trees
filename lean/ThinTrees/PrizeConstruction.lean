module

public import ThinTrees.PrizeSearch
public import ThinTrees.CostConstruction

@[expose] public section

/-! # The deterministic prize algorithm and the cost reduction

The power-of-two search never uses the unknown light-spanner constant.
The bound on independence queries includes all guessed values and the
possible greedy fallback. At η = 1/2 this gives the prize routine for
the signed-cost oracle of Section 1.3.
-/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch Finset

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph n m} {B : Set (Label m)}
  {x d p : QVector m} {η : ℚ} {oracle : Label m → Bool}

noncomputable def constant (Cf : ℝ) (Λ₀ : ℕ) := prizeConstant Cf (2*Λ₀) + Λ₀

lemma constant_pos (hf : 0 < Cf) (Λ₀ : ℕ) : 0 < constant Cf Λ₀ := by
  unfold constant
  linarith [prizeConstant_one hf (2*Λ₀),Nat.cast_nonneg (α := ℝ) Λ₀]

structure FaceRoutine (G : Graph n m) (Cf : ℝ) where
  run : QVector m → Label m
  spec : ∀ z, real z ∈ G.poly →
    run z ∈ G.faceBases (real z) ∧ G.Thin Cf (real z) (run z)

namespace Half
variable (A : Half m Λ₀) (F : FaceRoutine G Cf)

def solve (x d p : QVector m) (η : ℚ) : IndependencePlan m (Label m) :=
  let w := walk G (F.run x)
  let trial := fun i : ℕ => A.trial G w p d η (2^i)
  search trial (accepts p d η) (greedyPlan p m univ ∅) 0 (Nat.clog 2 m + 1)

def queryBound (η : ℚ) := (Nat.clog 2 m + 1) * A.trialBudget η + m

/-- Search works with any thin reference tree and unit lower bounds on the cuts. -/
theorem solve_spec_with_tree {T : Label m} (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀)
    (hx : ∀ s, NontrivialCut s → 1 ≤ mass G s (real x)) (hT : G.Connects T)
    (hthin : G.Thin Cf (real x) T)
    (ht : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hd : ∀ i, 0 ≤ real d i) (hdx : ∀ i, real d i ≤ real x i) (hi : real d ∈ independencePoly B)
    (hp : ∀ i, 0 ≤ real p i) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) :
    let plan := search (fun i : ℕ => A.trial G (walk G T) p d η (2^i))
      (accepts p d η) (greedyPlan p m univ ∅) 0 (Nat.clog 2 m + 1)
    let I := plan.run oracle
    plan.cost oracle ≤ A.queryBound η ∧ I ∈ independentSets B ∧
      (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I) ∧
      G.Thin (constant Cf Λ₀ / (η:ℝ)^20) (real x) I := by
  let w := walk G T
  obtain ⟨hw,_,hc⟩ := walk_spec G hn hT
  have hw' (s) (hs : NontrivialCut s) : (changes s w : ℝ) ≤ 2 * Cf * mass G s (real x) := by
    rw [mul_assoc]
    exact (hc s).trans (mul_le_mul_of_nonneg_left (hthin s hs) (by norm_num))
  let t := fun i : ℕ => A.trial G w p d η (2^i)
  let pass := fun i => accepts p d η ((t i).run oracle)
  have hs (i : ℕ) := A.trial_spec hw hw' ht hb hex hx hd hdx (rank_of_independencePoly hi)
    hp he hu hf (Nat.one_le_pow i 2 (by decide))
  have ha (i : ℕ) (h : Λ₀ ≤ 2^i) : pass i = true := (accepts_iff _ _ _ _).mpr ((hs i).2.2.1 h)
  obtain ⟨hq,hr⟩ := search_spec t (accepts p d η) (greedyPlan p m univ ∅)
    (fun i => (hs i).1) 0 (Nat.clog 2 m + 1)
  obtain ⟨hq',hr'⟩ := greedyPlan_spec ht p m univ ∅
  have ho := doubling m Λ₀ hΛ pass ha
  refine ⟨hq.trans (Nat.add_le_add_left hq' _),?_⟩
  rw [hr]
  cases hh : firstHit pass 0 (Nat.clog 2 m + 1) with
  | some i =>
    rw [hh] at ho
    obtain ⟨_,hmax,hgood⟩ := ho
    simp only
    refine ⟨(hs i).2.1,(accepts_iff _ _ _ _).mp hgood,fun s h => ((hs i).2.2.2 s h).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (hx s h))
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) Λ₀))
    have hM := momentBound_nonneg
    unfold prizeConstant
    gcongr
  | none =>
    rw [hh] at ho
    have hm : m < Λ₀ := ho
    simp only [hr']
    obtain ⟨hg,hv⟩ := Greedy.fallback B (real p) hb hex hp hi
    have hP : 0 ≤ cost (real p) (real d) := sum_nonneg fun i _ => mul_nonneg (hp i) (hd i)
    refine ⟨hg,(mul_le_of_le_one_left hP (by linarith)).trans hv,fun s h => ?_⟩
    rw [incidence_sum]
    have ha' : (m:ℝ) ≤ constant Cf Λ₀ := by
      have hl : (m:ℝ) < Λ₀ := by exact_mod_cast hm
      unfold constant
      linarith [prizeConstant_one hf (2*Λ₀)]
    have hK := constant_pos hf Λ₀
    calc
      _ ≤ (m:ℝ) := Nat.cast_le.mpr (by simpa [Greedy.best] using card_le_univ (Greedy.best B (real p) ∩ G.cut s))
      _ ≤ constant Cf Λ₀ := ha'
      _ ≤ constant Cf Λ₀ / (η:ℝ)^20 := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_of_le_one_right hK.le (pow_le_one₀ he.le hu.le)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (hx s h)

theorem solve_spec (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) (hx : real x ∈ G.poly)
    (ht : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hd : ∀ i, 0 ≤ real d i) (hdx : ∀ i, real d i ≤ real x i) (hi : real d ∈ independencePoly B)
    (hp : ∀ i, 0 ≤ real p i) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1) :
    let plan := A.solve F x d p η
    let I := plan.run oracle
    plan.cost oracle ≤ A.queryBound η ∧ I ∈ independentSets B ∧
      (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I) ∧
      G.Thin (constant Cf Λ₀ / (η:ℝ)^20) (real x) I := by
  obtain ⟨hT,hthin⟩ := F.spec _ hx
  exact A.solve_spec_with_tree hn hf hΛ (G.cut_lower hx) hT.1.1 hthin ht hb hex hd hdx hi hp he hu

/-- No additional prize or independence algorithm is required by the
signed-cost reduction once one has the face and half routines. -/
def components (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀) :
    CostLP.Components G Cf (constant Cf Λ₀ / (1/2)^20) where
  face := F.run
  face_spec := F.spec
  prize z p t := (A.solve F z z p (1/2)).run t
  prize_spec z p hz hp B hb hex hi t ht := by
    have h := A.solve_spec F hn hf hΛ hz ht hb hex (G.nonneg hz) (fun _ => le_rfl) hi
      (p := p) (fun i => by unfold real; exact_mod_cast hp i)
      (η := 1/2) (by norm_num) (by norm_num)
    obtain ⟨_,hI,hp',hc⟩ := h
    refine ⟨hI,?_,?_⟩
    · push_cast at hp'
      linarith only [hp']
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hc

end Half
end ThinTrees.PrizeAlgorithm
