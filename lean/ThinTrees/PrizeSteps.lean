module

public import ThinTrees.PrizeWalk
public import ThinTrees.PrizeHalving

@[expose] public section

/-! # Executing the dyadic levels of prize preservation

The state is an integer vector, never a list of copies. The carried
denominator is the power of two determined by the current level.
The query bound sums the costs along the actual adaptive path.
-/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch Finset

variable {n m Λ₀ Λ : ℕ} {G : Graph n m} {w : List (Fin n)} {p : QVector m}
  {η : ℚ} {oracle : Label m → Bool} {B : Set (Label m)}

abbrev State (m : ℕ) := Fin m → ℕ

def oddSet (v : State m) := univ.filter fun e => v e % 2 = 1
def base (v : State m) : State m := fun e => v e / 2
def next (v : State m) (J : Label m) : State m := fun e => base v e + mark J e
def accuracy (η : ℚ) (j : ℕ) := η / (16 * ((j:ℚ)+1)^2)
noncomputable def values (j : ℕ) (v : State m) : EdgeVec m := fun i => (v i : ℝ) / ↑(2^j:ℕ)
def support (v : State m) : Label m := univ.filter fun e => v e = 1

lemma accuracy_cast (η : ℚ) (j : ℕ) : (accuracy η j : ℝ) = eps η j := by
  simp [accuracy,eps]

lemma odd_eq (v : State m) : v = counts (base v) ∅ (oddSet v) := by
  ext e
  by_cases h : v e % 2 = 1 <;> simp [base,counts,mark,oddSet,h] <;> omega

lemma scaled (j : ℕ) (v : State m) (i : Fin m) :
    ((2^j:ℕ):ℝ) * values j v i = (v i:ℝ) := by
  unfold values
  have : (0:ℝ) < ↑(2^j:ℕ) := by positivity
  field_simp

lemma grid (j : ℕ) (v : State m) : OnGrid (2^j) (values j v) :=
  fun i => ⟨_,scaled j v i⟩

lemma limits (j : ℕ) (v : State m) (hy : RankBounds B (values j v)) (i : Fin m) :
    v i ≤ 2^j := by
  have hf := (rank_iff_fits (by positivity : 0 < 2^j) (scaled j v)).mp hy {i}
  have hb : baseRank B {i} ≤ 1 := by
    unfold baseRank
    exact Finset.sup_le fun T _ => (card_le_card (show T ∩ {i} ⊆ {i} from inter_subset_right)).trans (by simp)
  rw [sum_singleton] at hf
  exact hf.trans ((Nat.mul_le_mul_left _ hb).trans (by simp))

namespace Half
variable (A : Half m Λ₀)

def increments (G : Graph n m) (w : List (Fin n)) (p : QVector m) (η : ℚ)
    (Λ j : ℕ) (v : State m) : IndependencePlan m (Label m) :=
  let O := oddSet v
  if O = ∅ then .done ∅
  else A.run Λ (2^j) (base v) O (endpoints G w O) p (accuracy η j)

def budget (j : ℕ) := 2*m^3*(A.queries (2^j) + 1)*m

theorem step (hw : ∀ v, v ∈ w) (ht : Correct B oracle) (hb : B.Nonempty)
    (hex : HasExchange B) (hp : ∀ i, 0 ≤ real p i) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1)
    (hΛ : 1 ≤ Λ) (j : ℕ) (v : State m)
    (hy : RankBounds B (values (j+1) v)) (hy0 : ∀ i, real p i = 0 → values (j+1) v i = 0) :
    let plan := A.increments G w p η Λ j v
    let z := values j (next v (plan.run oracle))
    plan.cost oracle ≤ A.budget j ∧ RankBounds B z ∧ (∀ i, real p i = 0 → z i = 0) ∧
      (Λ₀ ≤ Λ → (1 - 2 * eps η j) * cost (real p) (values (j+1) v) ≤ cost (real p) z) ∧
      ∀ s, mass G s z ≤ (1 + 4 * eps η j) * mass G s (values (j+1) v) +
        charge η Λ j * changes s w := by
  let O := oddSet v
  let a := base v
  have hv (i) : ((2*2^j : ℕ) : ℝ) * values (j+1) v i = (counts a ∅ O i : ℝ) := by
    rw [← pow_succ',scaled]
    exact congrArg (fun f : State m => (f i:ℝ)) (odd_eq v)
  have hf := (rank_iff_fits (by positivity : 0 < 2 * 2^j) hv).mp hy
  have hyz (i) (hi : real p i = 0) : a i = 0 ∧ i ∉ O := by
    have h := hv i
    rw [hy0 i hi,mul_zero] at h
    by_cases hio : i ∈ O <;> simp [counts,mark,hio] at h ⊢ <;> grind
  let plan := A.increments G w p η Λ j v
  let J := plan.run oracle
  have ho : plan.cost oracle ≤ A.budget j ∧ ∃ R ⊆ O, afterRounding B (2^j) a R ∧ J ⊆ R ∧
      (Λ₀ ≤ Λ → (1/2-eps η j)*cost (real p) (incidence O) ≤ cost (real p) (incidence J)) ∧
      ∀ s, mass G s (incidence J) ≤
        (1/2 + 2 * eps η j) * mass G s (incidence O) + 2 * (Λ / eps η j ^ 20) * changes s w := by
    rcases O.eq_empty_or_nonempty with h|h
    · have hp' : plan = .done ∅ := by simp [plan,increments,show oddSet v = ∅ from h]
      have hok : afterRounding B (2^j) a ∅ := by
        have hm := legal_moves hb hex (2^j) a O ∅ hf
        rw [h] at hm
        cases hm with
        | done hh => exact hh
        | single hh => simp at hh
        | pair hh => simp at hh
      refine ⟨by simp [hp',Plan.cost],∅,empty_subset _,hok,?_,?_,?_⟩
      · simp [J,hp',Plan.run]
      · simp [J,hp',Plan.run,h,cost_incidence]
      · intro s
        simp [J,hp',Plan.run,h,mass,incidence]
        have := eps_pos he j
        positivity
    have hpo (i) (hi : i ∈ O) : 0 < real p i :=
      (hp i).lt_of_ne fun hh => (hyz i hh.symm).2 hi
    obtain ⟨hl,hchanges⟩ := endpoints_spec G w hw O
    have ha := A.spec ht hb hex hΛ (show 0 < 2^j by positivity) h hf hl
      (p := p) hp hpo (ε := accuracy η j) (by rw [accuracy_cast]; exact eps_pos he j)
      (by rw [accuracy_cast]; exact eps_small hu j)
    simp only [accuracy_cast] at ha
    have hh : plan = A.run Λ (2^j) a O (endpoints G w O) p (accuracy η j) := by
      simp [plan,increments,show oddSet v ≠ ∅ from h.ne_empty,a,O]
    unfold J
    rw [hh]
    obtain ⟨hq,R,hr,hk,hj,hpr,hcut⟩ := ha
    refine ⟨hq.trans ?_,R,hr,hk,hj,hpr,
      increment_cuts G w (eps_pos he j) (eps_small hu j) hchanges hcut⟩
    have hcard : O.card ≤ m := by simpa using card_le_univ O
    unfold budget
    gcongr
  obtain ⟨hq,R,hr,hk,hj,hpr,hcut⟩ := ho
  obtain ⟨hz,_,hz0,hpr',hcut'⟩ :=
    round_increments G w hp he (j := j) hv hyz hr hk hj hpr hcut
  exact ⟨hq,hz,hz0,hpr',hcut'⟩

def levels (G : Graph n m) (w : List (Fin n)) (p : QVector m) (η : ℚ) (Λ : ℕ) :
    ℕ → State m → IndependencePlan m (Label m)
  | 0, v => .done (support v)
  | j+1, v => (A.increments G w p η Λ j v).bind fun J =>
    levels G w p η Λ j (next v J)

theorem levels_spec (hw : ∀ v, v ∈ w) (ht : Correct B oracle) (hb : B.Nonempty)
    (hex : HasExchange B) (hp : ∀ i, 0 ≤ real p i) (he : (0:ℝ) < η) (hu : (η:ℝ) < 1)
    (hΛ : 1 ≤ Λ) (j : ℕ) (v : State m)
    (hy : RankBounds B (values j v)) (hy0 : ∀ i, real p i = 0 → values j v i = 0) :
    let plan := A.levels G w p η Λ j v
    let I := plan.run oracle
    plan.cost oracle ≤ ∑ i ∈ range j, A.budget i ∧ I ∈ independentSets B ∧
    (Λ₀ ≤ Λ → (1 - 2 * losses η j) * cost (real p) (values j v) ≤ cost (real p) (incidence I)) ∧
    ∀ s, mass G s (incidence I) ≤ Real.exp (4 * losses η j) *
      (mass G s (values j v) + charges η Λ j * changes s w) := by
  induction j generalizing v with
  | zero =>
    obtain ⟨I,hi,heq⟩ := independent_of_unit_grid hb hy (by simpa using grid 0 v)
    have hs : support v = I := by
      ext e
      have hh := (congrFun heq e).symm
      by_cases h : e ∈ I <;> simp [values,incidence,h] at hh <;> simp [support,hh,h]
    simp [levels,Plan.cost,Plan.run,hs,heq,hi,losses,charges]
  | succ j ih =>
    let plan := A.increments G w p η Λ j v
    let u := next v (plan.run oracle)
    obtain ⟨hq,hz,hz0,hpr,hcut⟩ := A.step (G := G) hw ht hb hex hp he hu hΛ j v hy hy0
    obtain ⟨hq',hi,hpi,hci⟩ := ih u hz hz0
    simp only [levels,Plan.run_bind,Plan.cost_bind,sum_range_succ]
    refine ⟨?_,hi,level_bounds G w hp he hu (grid (j+1) v) hpr hcut hpi hci⟩
    rw [add_comm]
    exact add_le_add hq' hq

end Half
end ThinTrees.PrizeAlgorithm
