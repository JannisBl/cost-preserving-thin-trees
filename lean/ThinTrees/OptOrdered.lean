module

public import ThinTrees.OptPSDCut

@[expose] public section

/-! # Ordered rational separation in the proof of Lemma 3.6

First reject a negative direction in any bin. After checking the explicit
constraints and objective, use integer submodular minimization once per
bin until a violated determinant inequality is found.
-/

noncomputable section
namespace ThinTrees.Midpoint.Program
open Optimization

variable {E G B : Type*} [DecidableEq E] [Fintype E]
  {P : Program (E × Bool) E G B} {σ : E → ℝ} {U : Finset E}
  {X : Point (E × Bool) E G B} {β : ℝ} {ω : ℚ}
  {minimize : (Finset E → ℤ) → Finset E}

def scanEntropy (minimize : (Finset E → ℤ) → Finset E) (U : Finset E) (ω : ℚ)
    (K : B → Matrix (E × Bool) (E × Bool) ℚ) (z : B → E → ℚ) :
    List B → ℕ × Option (B × Finset E)
  | [] => (0,none)
  | j :: js =>
    let h := ω / (16 * ((Fintype.card E : ℚ)+1)^2)
    let a := integerScore (K j) (z j) U h
    let H := minimize (rounded a)
    if h * (a H : ℚ) < -2*h then (1,some (j,H)) else
      let tail := scanEntropy minimize U ω K z js
      (tail.1 + 1,tail.2)

theorem Data.scan_entropy (hd : P.Data σ) (hmin : Minimizer E minimize)
    (hω : 0 < ω) (hx : P.Explicit σ U X)
    {K : B → Matrix (E × Bool) (E × Bool) ℚ} {z : B → E → ℚ}
    (hK : ∀ j, X.K j = realMatrix (K j)) (hz : ∀ j, X.z j = fun e => (z j e : ℝ))
    (js : List B) :
    let out := scanEntropy minimize U ω K z js
    out.1 ≤ js.length ∧ match out.2 with
      | none => ∀ j ∈ js, ∀ F, -(ω:ℝ) ≤ P.margin U X j F
      | some (j,F) => j ∈ js ∧ P.margin U X j F < 0 := by
  induction js with
  | nil => simp [scanEntropy]
  | cons j js ih =>
    let h := ω / (16 * ((Fintype.card E : ℚ)+1)^2)
    let a := integerScore (K j) (z j) U h
    let H := minimize (rounded a)
    have hk := hx.psd j
    rw [hK] at hk
    obtain ⟨hsub, hquery⟩ := rational_query (K j) (z j) U h hk hω rfl
    obtain ⟨hbad,hgood⟩ := hquery H (hmin _ hsub)
    simp only [scanEntropy, List.length_cons]
    split
    · rename_i ht
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), List.mem_cons_self, ?_⟩
      rw [hd.margin_eq, hK, hz]
      exact hbad ht
    · rename_i ht
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      have htail := ih.2
      cases he : (scanEntropy minimize U ω K z js).2 with
      | none =>
        rw [he] at htail
        refine List.forall_mem_cons.mpr ⟨fun F => ?_, htail⟩
        rw [hd.margin_eq, hK, hz]
        exact hgood (le_of_not_gt ht) F
      | some p =>
        obtain ⟨k,F⟩ := p
        rw [he] at htail
        exact ⟨List.mem_cons_of_mem _ htail.1,htail.2⟩

/-- The order of the two scans can be fixed before the ellipsoid query.
Only the finitely many explicit inequalities remain to be tested between
the scans. The final acceptance criterion uses the relaxed margins. -/
theorem Data.ordered_separation [Fintype B] (hd : P.Data σ)
    (hmin : Minimizer E minimize) (hω : 0 < ω)
    (hs : P.Slice σ U X) (hr : RationalBins X) : P.Reply σ U β ω X := by
  classical
  choose K z hK hz using hr
  let js := (Finset.univ : Finset B).toList
  have hj : ∀ j, j ∈ js := by simp [js]
  let order := (Finset.univ : Finset (E × Bool)).toList
  have hp := firstNegative_cut (β := β) (order := order) (by simp [order])
    hs (K := K) hK hj
  cases he : firstNegative order K js with
  | some p =>
    obtain ⟨j,v⟩ := p
    rw [he] at hp
    exact .inl hp.2
  | none =>
    rw [he] at hp
    by_cases hx : P.Explicit σ U X
    · by_cases hb : β ≤ P.objective X.N X.s
      · have hout := (hd.scan_entropy hmin hω hx hK hz js).2
        cases he' : (scanEntropy minimize U ω K z js).2 with
        | none =>
          rw [he'] at hout
          exact .inr ⟨hx,hb,fun j => hout j (hj j)⟩
        | some p =>
          obtain ⟨j,F⟩ := p
          rw [he'] at hout
          exact .inl (entropy_cut hx j (F := F) hout.2)
      · exact .inl (by by_contra hc; exact hb (NoCut.objective hc))
    · exact .inl (by by_contra hc; exact hx { NoCut.explicit hc hs with psd := hp })

end ThinTrees.Midpoint.Program
