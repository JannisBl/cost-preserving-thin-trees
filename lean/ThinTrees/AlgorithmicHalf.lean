module

public import ThinTrees.MoveHalving
public import ThinTrees.TerminalDKV
public import ThinTrees.OptEllipsoid

@[expose] public section

/-! # One rational halving step with the three external optimization interfaces

The integer minimizer for rank tests is a query tree. The other procedures
are supplied through the postconditions of IFF, GLS and dKV. All estimates
refer to the same normalized program and sign decisions.
-/

namespace ThinTrees
open Midpoint

namespace MoveSearch

variable {m : ℕ} {O : Subsets m}

abbrev Tests (m : ℕ) := Subsets m → Subsets m → ℚ → ℚ → ℚ → Bool

def estimate (tests : Tests m) (M r ε : ℚ) (O : Subsets m) : Estimate m :=
  fun U R => Program.optimize (tests U R) M r (ε^2 / (16 * O.card))

variable {G D : Type} {P : Program (↥O × Bool) ↥O G D} {ord : Active.Order O}

/-- Exact rational parameters to be passed to the threshold algorithm. -/
theorem parameters [Fintype D] {w : ↥O → ℚ} {t : D → ℚ} {c : ℚ}
    (hw : ∀ e, (w e:ℝ) = P.p e) (ht : ∀ b, (t b:ℝ) = P.t b) (hc : (c:ℝ) = P.C) :
    ∃ M r : ℚ, (M:ℝ) = P.M ∧ (r:ℝ) = P.radius := by
  obtain ⟨M,hM⟩ := Program.rational_M (P := P) ⟨c,hc⟩
  obtain ⟨r,hr⟩ := Program.rational_radius (P := P) (fun e => ⟨w e,hw e⟩)
    (fun b => ⟨t b,ht b⟩)
  exact ⟨M,r,hM,hr⟩

theorem accurate [Fintype D] (hO : O.Nonempty) (hs : P.RootSetup ord)
    (hl : ∀ e, P.left e = (e,false)) (hr : ∀ e, P.right e = (e,true))
    {ε M r : ℚ} (he : (ε:ℝ) = P.ε) (hM : (M:ℝ) = P.M) (hr' : (r:ℝ) = P.radius)
    {minimize : (Finset ↥O → ℤ) → Finset ↥O} (hmin : Program.Minimizer ↥O minimize)
    {tests : Tests m} (hgls : ∀ U R, P.GLS (signs O R) (free O U) (tests U R)) :
    Accurate O P.costScore (fun U R => (estimate tests M r ε O U R:ℝ))
      (P.ε^2 / (16 * O.card)) := by
  intro U R _ _ _
  have hd : P.Data (signs O R) := by
    refine ⟨hs.eps_le, ?_, hs.grid_max, hs.bin_pos, hl, hr, ?_⟩
    · intro e
      refine ⟨hs.prizes e, ?_⟩
      rw [← hs.normalized]
      exact Finset.single_le_sum (fun i _ => P.prize_nn i) (Finset.mem_univ _)
    · intro e
      unfold signs
      split <;> simp
  have hp : 0 < ε := by exact_mod_cast (show (0:ℝ) < ε by rw [he]; exact P.eps_pos)
  have hu : ε ≤ 1/16 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [he]
    exact hs.eps_le
  have hc : (1:ℚ) ≤ O.card := by exact_mod_cast Finset.card_pos.mpr hO
  have hv : 0 < ε^2 / (16 * (O.card:ℚ)) := by positivity
  have hv' : ε^2 / (16 * (O.card:ℚ)) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h := hd.optimize_correct hmin (hgls U R) hM.ge hr' hv hv'
  simpa only [Program.costScore,estimate,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_natCast,he] using h

abbrev Solver (O : Subsets m) := Subsets m → ℚ → SDP.RationalVariables (↥O × Bool) ↥O

def retained (solve : Solver O) (ε : ℚ) (R : Subsets m) :=
  keep R (fun i => if hi : i ∈ O then (solve R (ε^2/4)).d ⟨i,hi⟩ else 0) ε

/-- The oracle calls for rank constraints are bounded on the executed
path. Prize and cut bounds apply to the same retained set. -/
theorem algorithmic_half (hls : SpannerInput) :
    ∃ Λ₀ : ℕ, 1 ≤ Λ₀ ∧ ∀ {m k q Λ : ℕ} {O : Subsets m} {a : Fin m → ℕ}
      {B : Set (Subsets m)} {oracle : Subsets m → Bool} {searcher : MinPlan m},
    Correct B oracle → B.Nonempty → HasExchange B → Minimizes searcher q (2*k*m) →
    O.Nonempty → fits B (2*k) (counts a ∅ O) →
    ∀ {G D : Type} [Fintype D] (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O),
    P.RootSetup ord → P.C = Λ/P.ε^20 → 1 ≤ P.C →
    (∀ e, P.left e = (e,false)) → (∀ e, P.right e = (e,true)) →
    ∀ (l : List (Ends m)), (∀ x : Ends m → ℝ, (∑ ij ∈ Active.path ord,
      (x (Active.embed ij.1) - x (Active.embed ij.2))^2) = pathEnergy x l) →
    ∀ (p : Fin m → ℚ) (ε c M r : ℚ) (w : ↥O → ℚ),
    (∀ i, 0 ≤ (p i:ℝ)) → 0 < cost (fun i => p i) (incidence O) →
    (∀ e : ↥O, P.p e = (p e.val:ℝ) / cost (fun i => p i) (incidence O)) →
    (ε:ℝ) = P.ε → (c:ℝ) = P.C → (∀ e, (w e:ℝ) = P.p e) →
    (M:ℝ) = P.M → (r:ℝ) = P.radius →
    ∀ {minimize : (Finset ↥O → ℤ) → Finset ↥O}, Program.Minimizer ↥O minimize →
    ∀ (tests : Tests m), (∀ U R, P.GLS (signs O R) (free O U) (tests U R)) →
    ∀ (solve : Subsets m → ℚ → SDP.RationalVariables (↥O × Bool) ↥O),
    (∀ R g, SDP.DKV P (signs O R) g (solve R)) →
    let run := sign searcher k a (estimated p ε O (estimate tests M r ε O)) O.card O ∅
    let R := run.run oracle
    run.cost oracle ≤ 2*O.card^3*(q+1)*m ∧ R ⊆ O ∧ afterRounding B k a R ∧
    ∃ J ⊆ R, J = retained solve ε R ∧ (Λ₀ ≤ Λ → (1/2-(ε:ℝ))*cost (fun i => p i) (incidence O) ≤
      cost (fun i => p i) (incidence J)) ∧ HalfCuts l O J ε (Λ / (ε:ℝ)^20) := by
  obtain ⟨Λ₀,h₀,hroot⟩ := Program.root_bound hls
  refine ⟨Λ₀,h₀,?_⟩
  intro m k q Λ O a B oracle searcher h hb hex hm hO hf G D _ P ord hs hC hC'
    hl hr l henergy p ε c M r w hp hp' hnorm he hc hw hM hr' minimize hmin tests hgls solve hd
  refine half_with (Λ₀ := Λ₀) (Λ := Λ) (l := l) (V := P.costScore) h hb hex hm hO hf hp
    (show (0:ℝ) < ε by rw [he]; exact P.eps_pos) ?_ (fun R J => J = retained solve ε R) ?_
  · refine ⟨P.canChoose,?_,?_,?_⟩
    · intro hΛ
      have hu : free O O = Finset.univ := by ext; simp [free]
      rw [Program.costScore,hu,he]
      exact hroot Λ hΛ P ord hs hC _
    · rw [he]
      exact accurate hO hs hl hr he hM hr' hmin hgls
    · intro R hR
      obtain ⟨g,_,hg⟩ := hs.terminal_setup hC' hO
      obtain ⟨d,_,hf',ht⟩ := P.terminal_dkv hg _ hp' hnorm hs.normalized hl hr l
        (by rw [hs.path]; exact henergy) R hR hc he hw (hd R g)
      rw [he,← hC]
      exact ⟨_,hf',ht⟩

  · intro R hR
    obtain ⟨g,_,hg⟩ := hs.terminal_setup hC' hO
    obtain ⟨d,hd',hf',ht⟩ := P.terminal_dkv hg _ hp' hnorm hs.normalized hl hr l
      (by rw [hs.path]; exact henergy) R hR hc he hw (hd R g)
    rw [← he, hC, ← he] at hf'
    rw [← he] at ht
    obtain ⟨hj, hcuts, hpaid⟩ := finish hp hf'
    refine ⟨_,hj,?_,hcuts,hpaid.trans ht⟩
    apply Finset.filter_congr
    intro i hi
    have hio := hR hi
    simp only [hio, ↓reduceDIte]
    exact iff_of_eq (congrArg (fun x => x < ε) (hd' ⟨i,hio⟩))

end MoveSearch
end ThinTrees
