module

public import ThinTrees.CostTimeBuild
public import ThinTrees.PrizeReduction

@[expose] public section

/-! # Independence queries and graph scans per signed objective

The plan first executes the actual prize plan, then appends one test
per edge in the face-preserving tree. The cost of a test includes the
two directed scans in every step of every edge-deletion search.
-/

namespace ThinTrees.CostLP
open Finset Marginal MoveSearch PrizeAlgorithm

variable {n m Λ₀ Q : ℕ} {G : Graph n m} {Cf : ℝ}

def growPlan : List (Fin m) → Label m → IndependencePlan m (Label m)
  | [], I => .done I
  | e::es, I => .ask (insert e I) fun b => growPlan es (if b then insert e I else I)

theorem growPlan_spec (l : List (Fin m)) (I : Label m) (test : Label m → Bool) :
    (growPlan l I).run test = grow test l I ∧ (growPlan l I).cost test = l.length := by
  induction l generalizing I with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    simp only [growPlan,Plan.run,Plan.cost,grow,List.length_cons]
    exact ⟨(ih _).1,congrArg Nat.succ (ih _).2⟩

def independentBound (n m : ℕ) := 8*m + m*(1 + n*(2*m)) + 1

namespace Formulation

/-- Measured evaluation with fixed-width mask scans. At a leaf each
deleted edge contributes one final endpoint check, and each of n steps
filters the remaining labels twice. Both branches of a split are charged. -/
def measured : Formulation m → Label m → Label m → Bool × ℕ
  | .leaf r G Z, A, I =>
    (decide (I ⊆ A ∧ Disjoint I Z) && acyclic G I,
      2*m + (∑ e ∈ I, (1 + r*(2*(I.erase e).card))) + 1)
  | .split D L R, A, I =>
    let l := measured L (A ∩ D) (I ∩ D)
    let r := measured R (A ∩ Dᶜ) (I ∩ Dᶜ)
    (l.1 && r.1, l.2 + r.2 + (8*m+1))

theorem measured_spec (P : Formulation m) (A I : Label m) (hn : P.maxOrder ≤ n) :
    (P.measured A I).1 = P.test A I ∧
      (P.measured A I).2 ≤ P.nodes * independentBound n m := by
  induction P generalizing A I with
  | leaf r G Z =>
    change r ≤ n at hn
    refine ⟨rfl,?_⟩
    have hI : I.card ≤ m := by simpa using card_le_univ I
    have hs : (∑ e ∈ I, (1 + r*(2*(I.erase e).card))) ≤ m * (1+n*(2*m)) := by
      calc
        _ ≤ ∑ _e ∈ I, (1 + n*(2*m)) := by
          apply sum_le_sum
          intro e he
          have he' := (card_le_card (erase_subset e I)).trans hI
          gcongr
        _ ≤ _ := by rw [sum_const,smul_eq_mul]; gcongr
    simp only [measured,nodes,one_mul,independentBound]
    omega
  | split D L R hl hr =>
    rw [maxOrder,max_le_iff] at hn
    obtain ⟨he,hl⟩ := hl (A ∩ D) (I ∩ D) hn.1
    obtain ⟨he',hr⟩ := hr (A ∩ Dᶜ) (I ∩ Dᶜ) hn.2
    simp only [measured,test,nodes,he,he',true_and,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add hl hr) (by unfold independentBound; omega)

end Formulation

variable (A : Half m Λ₀) (F : FaceRoutine G Cf)

def plan (z p : QVector m) : IndependencePlan m (Label m) :=
  (A.solve F z z p (1/2)).bind fun I => growPlan ((F.run z).sort (· ≤ ·)) I

/-- A single upper bound Q for integer minimization on multiplicities
k < 8m suffices at the fixed accuracy one half. -/
def queryCount (m Q : ℕ) := (m+1) * (8*m * (2*m^3*(Q+1)*m)) + m + m

theorem guess_bound (hq : ∀ k < 8*m, A.queries k ≤ Q) :
    A.queryBound (1/2) + m ≤ queryCount m Q := by
  have he : height (1/2) m = Nat.clog 2 (8*m) := by
    unfold height
    rw [show (4*m:ℚ)/(1/2) = ((8*m:ℕ):ℚ) by push_cast;ring,Nat.ceil_natCast]
  have hs : A.trialBudget (1/2) ≤ 8*m * (2*m^3*(Q+1)*m) := by
    rw [Half.trialBudget,he]
    calc
      _ ≤ ∑ _i ∈ range (Nat.clog 2 (8*m)), 2*m^3*(Q+1)*m := by
        refine sum_le_sum fun i hi => ?_
        have h := hq _ (Nat.pow_lt_of_lt_clog (mem_range.mp hi))
        unfold Half.budget
        gcongr
      _ ≤ _ := by
        rw [sum_const,card_range,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  have h : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold Half.queryBound queryCount
  gcongr

theorem plan_spec (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀)
    (L : CutRoutine m) {z p : QVector m} (hz : real z ∈ G.poly) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ k < 8*m, A.queries k ≤ Q) :
    (plan A F z p).cost ((L.build n G z).1.test univ) ≤ queryCount m Q := by
  let test := (L.build n G z).1.test univ
  have hi := (L.build_spec n hn le_rfl hz).1.independence hn hz
  obtain ⟨hT,_⟩ := F.spec z hz
  have hs := A.solve_spec F hn hf hΛ hz (B := G.faceBases (real z)) (oracle := test) hi
    ⟨_,hT⟩ (G.face_exchange _) (G.nonneg hz) (fun _ => le_rfl) (G.face_independent hz)
    (p := p) (fun i => by unfold real; exact_mod_cast hp i) (η := 1/2) (by norm_num) (by norm_num)
  rw [plan,Plan.cost_bind,(growPlan_spec _ _ _).2,length_sort]
  exact (Nat.add_le_add hs.1 (by simpa using card_le_univ (F.run z))).trans (guess_bound A hq)

theorem run_plan (hn : 0 < n) (hf : 0 < Cf) (hΛ : 1 ≤ Λ₀)
    (L : CutRoutine m) (lp : PrimalDual) (x c : QVector m) :
    let zp := lp.solve (L.build n G x).1 (cap x) c
    (plan A F zp.1 zp.2).run ((L.build n G zp.1).1.test univ) =
      (A.components F hn hf hΛ).oracle L lp x c := by
  intro zp
  rw [plan,Plan.run_bind,(growPlan_spec _ _ _).1]
  rfl

end ThinTrees.CostLP
