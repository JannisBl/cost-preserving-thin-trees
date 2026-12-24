module

public import ThinTrees.TerminalOuter
public import ThinTrees.RootOrder
public import ThinTrees.RootProgram
public import ThinTrees.MidpointTerminal

@[expose] public section

/-! # Rational feasible deletion via de Klerk–Vallentin, Theorem 1.1

The external algorithm is given by its additive-error postcondition on
rational affine slices with the stated relative inner and outer balls.
The reduction here verifies the geometric inputs and converts the solver's
particular output to the terminal cost and cut guarantee.
-/

noncomputable section
namespace ThinTrees.Midpoint

namespace SDP

variable {V E G B : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {P : Program V E G B} {g : V} {σ : E → ℝ}

structure RationalVariables (V E : Type*) where
  d : E → ℚ
  α : V × V × V → ℚ

def RationalVariables.real (X : RationalVariables V E) : Variables V E :=
  ⟨fun e => X.d e, fun t => X.α t⟩

def rationalCenter (σ : E → ℝ) : RationalVariables V E where
  d e := if σ e = 1 then 3/4 else 0
  α t := if Distinct t then 1 / (100 * (Fintype.card V:ℚ)^6) else 0

omit [Fintype E] in
theorem rationalCenter_eq : (rationalCenter (V := V) σ).real = center σ := by
  unfold RationalVariables.real rationalCenter center
  congr 1
  · funext e
    simp [selected]
    split <;> norm_num
  · funext t
    by_cases ht : Distinct t <;> simp [ht]

/-- The specialized dKV postcondition. The independent inputs to the
affine relations are the rational coefficients C, ε, p and the 0/1 choice
of selected symbols. All pair and triangle matrices are integral. -/
def DKV (P : Program V E G B) (σ : E → ℝ) (g : V)
    (solve : ℚ → RationalVariables V E) : Prop :=
  ∀ (c ε : ℚ) (p : E → ℚ), (c:ℝ) = P.C → (ε:ℝ) = P.ε → (∀ e, (p e:ℝ) = P.p e) →
  ∀ (Z : RationalVariables V E) (r R : ℚ), 0 < r → 0 < R → Affine σ Z.real →
    (∀ X, Affine σ X → distanceSq P σ g X Z.real ≤ (r:ℝ)^2 → Primal P σ X) →
    (∀ X, Primal P σ X → distanceSq P σ g X Z.real ≤ (R:ℝ)^2) →
    ∀ δ : ℚ, 0 < δ → Primal P σ (solve δ).real ∧
      ∀ X, Primal P σ X → bill P.p (solve δ).real.d ≤ bill P.p X.d + δ

variable [DecidableEq E]

theorem Setup.approx (h : Setup P g) (hs : ∀ e, σ e = 1 ∨ σ e = -1)
    (hunit : ∑ e, P.p e = 1) {solve : ℚ → RationalVariables V E} (hd : DKV P σ g solve)
    {c ε : ℚ} {p : E → ℚ} (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε)
    (hp : ∀ e, (p e:ℝ) = P.p e) {δ : ℚ} (hδ : 0 < δ) :
    Primal P σ (solve δ).real ∧ bill P.p (solve δ).real.d ≤ P.value σ ∅ + δ := by
  have : Nonempty V := ⟨g⟩
  let r := 1/(200 * (Fintype.card V:ℚ)^6)
  let R := 20 * (c+1) * (Fintype.card V:ℚ)^3
  have hcp : 0 < c := by
    have ht := h.coeff
    rw [← hc] at ht
    have : (1:ℚ) ≤ c := by exact_mod_cast ht
    linarith
  have hr : (r:ℝ) = innerRadius V := by simp [r,innerRadius]
  have hR : (R:ℝ) = outerRadius P := by simp [R,outerRadius,hc]
  have h' := hd c ε p hc he hp (rationalCenter σ) r R
    (by unfold r; positivity) (by unfold R; positivity)
  rw [rationalCenter_eq,hr,hR] at h'
  obtain ⟨hf,hopt⟩ := h' (center_affine _) (fun _ => h.inner)
    (fun _ => h.outer) δ hδ
  refine ⟨hf,?_⟩
  have hl : bill P.p (solve δ).real.d - δ ≤ sInf (P.deletionCosts σ) := by
    apply le_csInf (P.deletion_nonempty σ)
    rintro _ ⟨d,α,hlo,hhi,ha,hq,rfl⟩
    exact sub_le_iff_le_add.mpr (hopt _ (primal_clip hlo hhi ha hq))
  exact sub_le_iff_le_add.mp (hl.trans (P.deletion_le_value σ hs hunit h.coeff h.path))

end SDP

namespace Program

open SDP
variable {m : ℕ} {O : Finset (Fin m)} {G B : Type*}
  (P : Program (↥O × Bool) ↥O G B)

/-- The exact conclusion of `terminal` with the rational coordinates
returned by the dKV solver, extended by zero on inactive labels. -/
theorem terminal_dkv {g : ↥O × Bool} (h : Setup P g)
    (p : EdgeVec m) (hp : 0 < cost p (incidence O))
    (hnorm : ∀ e : ↥O, P.p e = p e.val / cost p (incidence O))
    (hunit : ∑ e, P.p e = 1)
    (hl : ∀ e, P.left e = (e,false)) (hr : ∀ e, P.right e = (e,true))
    (l : List (Ends m))
    (henergy : ∀ x : Ends m → ℝ, (∑ ij ∈ P.path,
      (x (ij.1.1.val,ij.1.2) - x (ij.2.1.val,ij.2.2)) ^ 2) = pathEnergy x l)
    (R : Finset (Fin m)) (hrsub : R ⊆ O)
    {c ε : ℚ} {w : ↥O → ℚ} (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε)
    (hw : ∀ e, (w e:ℝ) = P.p e)
    {solve : ℚ → RationalVariables (↥O × Bool) ↥O} (hd : DKV P (signs O R) g solve) :
    ∃ d : Fin m → ℚ, (∀ e : ↥O, d e.val = (solve (ε^2 / 4)).d e) ∧
      DeletionFeasible O R l P.ε P.C (fun i => d i) ∧
      cost p (fun i => d i) ≤ cost p (incidence O) * (P.costScore ∅ R + P.ε ^ 2 / 4) := by
  have hs (e : ↥O) : signs O R e = 1 ∨ signs O R e = -1 := by
    unfold signs
    split <;> simp
  have he₀ : 0 < ε := by exact_mod_cast (show (0:ℝ) < ε by rw [he]; exact P.eps_pos)
  let X := solve (ε^2 / 4)
  obtain ⟨hf,hbill⟩ := h.approx hs hunit hd hc he hw (by positivity : 0 < ε^2 / 4)
  have ht : bill P.p X.real.d ≤ P.value (signs O R) ∅ + P.ε ^ 2 / 4 := by
    rw [← he]
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hbill
  let d := fun i => if hi : i ∈ O then X.d ⟨i,hi⟩ else 0
  refine ⟨d,fun e => by simp [d,X],?_⟩
  have hd' : (fun i => (d i:ℝ)) = extendDeletion X.real.d := by
    funext i
    by_cases hi : i ∈ O <;> simp [extendDeletion, d, hi, RationalVariables.real]
  rw [hd']
  exact P.terminal_lift p hp hnorm hl hr l henergy R hrsub X.real.d X.real.α
    hf.lo hf.hi hf.alpha hf.psd ht

/-- The concrete ordered program meets the path and dimension promises.
Choosing the inverse image of the final index implements the paper's ground. -/
theorem RootSetup.terminal_setup {G B : Type} {P : Program (↥O × Bool) ↥O G B}
    {ord : Active.Order O} (h : P.RootSetup ord) (hc : 1 ≤ P.C) (ho : O.Nonempty) :
    ∃ g, (ord g).val + 1 = Fintype.card (↥O × Bool) ∧ Setup P g := by
  let n := Fintype.card (↥O × Bool)
  have hn : 0 < n := by
    have : Nonempty ↥O := ho.to_subtype
    exact Fintype.card_pos
  let i : Fin n := ⟨n-1,by omega⟩
  refine ⟨ord.symm i, by rw [Equiv.apply_symm_apply]; exact Nat.sub_add_cancel hn, ⟨?_,?_,?_,hc,h.eps_le⟩⟩
  · simp [Fintype.card_prod]; omega
  · have hp : P.path.card ≤ (Finset.range (n-1)).card := by
      rw [h.path]
      apply Finset.card_le_card_of_injOn (fun ij => (ord ij.1).val)
      · intro ij hij
        have he := (Finset.mem_filter.mp hij).2
        change (ord ij.1).val ∈ Finset.range (n-1)
        rw [Finset.mem_range]
        unfold n
        omega
      · intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        change (ord a.1).val = (ord b.1).val at he
        exact Prod.ext (ord.injective (Fin.ext he)) (ord.injective (Fin.ext (by omega)))
    rw [Finset.card_range] at hp
    change _ ≤ n
    omega
  · rw [h.path]
    exact Active.path_bound ord

end Program
end ThinTrees.Midpoint
