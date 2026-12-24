module

public import ThinTrees.SigningTimeGlue
public import ThinTrees.CostIndependence

@[expose] public section

/-! # Simultaneous signing, search and tree assembly in a single step

All tests use the same rational joint discrepancy query. The number of
trees is computed by the forest partition test, independently of the
asymptotic constants in the guarantee. -/

noncomputable section
namespace ThinTrees
open Filter Finset Frame.Elimination Discrepancy MoveSearch

variable {n m b t q : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {Q : Bundle T b} {L : Matrix (Fin n) (Fin n) ℚ}

namespace Bundle

def graphicBound (m t q : ℕ) :=
  (t+1)*((q+1)*t*(m*t)) + ((m*t)*(t*((q+1)*t*(m*t))) + t*(m*t))

variable (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
  (S : Signer Q.Edge (Fin n ⊕ Q.Coord)) (o : Q.Solvers q)
  {test : Subsets m → Bool}

/-- The computed common size, and the scan of the original face labels
for each output tree. -/
def repackPlan (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (S : Signer Q.Edge (Fin n ⊕ Q.Coord)) (o : Q.Solvers q) :=
  let A := chosen h ht hb S
  let r := Q.largest o A
  Q.assemble o A r

theorem repack_spec (hTest : Correct (G.faceBases x) test) {K : ℝ}
    (hK : 0 ≤ K) (hbt : b ≤ t) (hl : (t:ℝ) - K*(t:ℝ)^(7/8:ℝ) ≤ b)
    (hsmall : (2300+K)*rate t ≤ 1/4) :
    let A := chosen h ht hb S
    let r := Q.largest o A
    let u := (2300+K)*rate t
    0 < r ∧ 2*r ≤ t ∧ (1/2-u)*t ≤ r ∧
    (Q.scanCost o A + Q.buildCost o A r ≤ graphicBound m t q) ∧
    (∑ j, (repackPlan h ht hb S o j).cost test) ≤ t*m ∧
    ∃ U : Pack G x r, (∀ j, (U j).val = (repackPlan h ht hb S o j).run test) ∧
      ∀ s, U.load s ≤ (1/2+u)*T.load s := by
  obtain ⟨⟨r,hr,hr',hlow,hs⟩,hcut⟩ := chosen_spec h ht hb S hK hbt hl hsmall
  let A := chosen h ht hb S
  obtain ⟨hlr,hur,hs'⟩ := Q.largest_spec o A hb hr' hs
  have hrt : Q.largest o A ≤ t := by omega
  obtain ⟨hv,hcost⟩ := Q.trees_spec o A hb hrt hs'
  obtain ⟨U,hu,hcu⟩ := Q.assemble_spec o A hTest hv
  exact ⟨hr.trans_le hlr,by change 2*Q.largest o A ≤ t; omega,
    hlow.trans (Nat.cast_le.mpr hlr),Nat.add_le_add (Q.scanCost_le o A hb) hcost,
    Q.assemble_calls o A test hrt,U,hu,fun s => (hcu s).trans (hcut s)⟩

/-- An already constructed face formulation supplies every independence test. -/
theorem test_correct {P : CostLP.Formulation m} (hx : x ∈ G.poly) (hp : P.Models G x) :
    Correct (G.faceBases x) (P.test univ) := hp.independence (by omega) hx

end Bundle

/-- The required finite instances of the integer submodular minimizer. -/
def PackingSolvers : Prop :=
  ∀ t m : ℕ, ∃ q : ℕ, ∀ d ≤ m*t, Nonempty (PackingAlgorithm.Optimizer d t 1 q)

/-- The Section 2.2 implication using the actual common-size search, rank
assignment, and greedy assembly. The real-input implication only needs
the abstract face test. For a rational input use Bundle.test_correct. -/
theorem repack_with_solver (ej : EJ) (hf : AuxiliaryForm) (hi : PackingSolvers) : Repacking := by
  classical
  obtain ⟨K,hK,hform⟩ := hf
  have hsmall : ∀ᶠ t : ℕ in atTop, (2300+K)*rate t ≤ 1/4 := by
    exact (tendsto_const_nhds.mul rate_limit).eventually (ge_mem_nhds
      (show (2300+K)*0 < 1/4 by norm_num))
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 (hform.and hsmall)
  refine ⟨t₀+1,2300+K,by omega,by positivity,?_⟩
  intro n m G x hx t ht T
  obtain ⟨h,hsmall⟩ := h₀ t (by omega)
  obtain ⟨b,hbt,hl,Q,L,hrat,hL⟩ := h G x hx T
  have ht0 : 0 < t := by omega
  have ht' : (0:ℝ) < t := by exact_mod_cast ht0
  obtain ⟨hr,_,_,_,hp⟩ := rate_bounds ht0
  have htb : (t:ℝ)/2 ≤ b := by
    linarith only [hl,ht',mul_le_mul_of_nonneg_left hp hK,
      mul_le_mul_of_nonneg_right hsmall ht'.le,mul_nonneg hr ht'.le]
  have hb : 1 ≤ b := Nat.cast_pos.mp (show (0:ℝ) < b by linarith)
  unfold IsRationalMatrix RationalValue at hrat
  choose A ha using hrat
  have he : L = castM (Matrix.of A) := by ext i j; exact ha i j
  rw [he] at hL
  obtain ⟨q,ho⟩ := hi t m
  let o : Q.Solvers q := fun i => Classical.choice (ho _ (Q.quotient_le i))
  let S : Signer Q.Edge (Fin n ⊕ Q.Coord) := Classical.choice (signer_exists ej)
  let test := fun A => decide (A ∈ independentSets (G.faceBases x))
  have hTest : Correct (G.faceBases x) test := fun _ => decide_eq_true_iff
  obtain ⟨hpos,hu,hlo,_,_,U,_,hcut⟩ :=
    Bundle.repack_spec hL ht0 hb S o hTest hK hbt hl hsmall
  exact ⟨_,U,(2300+K)*rate t,hpos,hu,by positivity,hsmall,le_rfl,hlo,hcut⟩

end ThinTrees
