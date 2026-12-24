module

public import ThinTrees.PackingScale
public import ThinTrees.RationalForm

@[expose] public section

/-! # Theorem 1.3 assuming Lemma 2.1
The first block is indexed by the original vertices except the ground.
The second block is the direct sum of quotient frames. The single set
`plus` selected by discrepancy is used in both arguments. -/

noncomputable section
namespace ThinTrees
open Filter Finset

/-- Existence part of Lemma 2.1 in the form used in Section 2.2.
Restrict A₀ to the b compatible trees, the set called A₁ in the text. -/
def AuxiliaryForm : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ} (G : Graph (n+1) m)
    (x : EdgeVec m), x ∈ G.poly → ∀ T : Pack G x t,
    ∃ b ≤ t, (t:ℝ) - K * (t:ℝ)^(7/8:ℝ) ≤ b ∧
      ∃ (Q : Bundle T b) (L : Matrix (Fin n) (Fin n) ℝ), IsRationalMatrix L ∧ Q.Controls L

theorem repack_of_form (nw : TreePackingTheorem) (ej : Discrepancy.EJ)
    (hf : AuxiliaryForm) : Repacking := by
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
  have hb' : (0:ℝ) < b := by linarith
  have hb : 1 ≤ b := Nat.cast_pos.mp hb'
  obtain ⟨hβ,hη,hη'⟩ := signing_parameters ht0 hb htb hK hsmall
  obtain ⟨a,hra,ha,ha',hcut⟩ := hL.whitened hrat ht0
  obtain ⟨u,hru,hu,hu',hrank⟩ := Q.frames hb
  have hsize (e) : a e ⬝ᵥ a e + u e ⬝ᵥ u e ≤ 2 * (3 * rate t ^ 2) := by
    linarith only [ha' e,hu' e,hβ]
  obtain ⟨plus,hplus,hproj⟩ := Discrepancy.signing ej
    (show (0:ℝ) < 1/(b:ℝ)^2 by positivity) (by positivity : 0 ≤ 3 * rate t ^ 2)
    (by unfold Frame.threshold; positivity : 0 ≤ Frame.threshold b)
    ha hu hsize hu' hra hru
  obtain ⟨r,hrp,hsize',hc,hthr⟩ := common_size ht0 hK hb hbt hl hη hη' hsmall
  have hpart (i : Fin Q.q) (k : ℕ) (part : Fin (Q.nv i + 1) → Fin (k+1))
      (hs : Function.Surjective part) :
      r*k ≤ (Q.between i part ∩ plus).card := by
    have hd := (mul_le_mul_of_nonneg_right hthr (Nat.cast_nonneg (α := ℝ) k)).trans
      (hproj _ k (hrank i k part hs))
    rw [mul_assoc] at hd
    have hpos : 0 < Frame.threshold b := by unfold Frame.threshold; positivity
    exact_mod_cast (mul_le_mul_iff_right₀ hpos).mp hd
  -- Choose the largest common feasible number, capped by t/2.
  classical
  let canPack (a : ℕ) := ∀ i k (part : Fin (Q.nv i + 1) → Fin (k+1)),
    Function.Surjective part → a*k ≤ (Q.between i part ∩ plus).card
  let r' := Nat.findGreatest canPack (t/2)
  have hlow : r ≤ r' := Nat.le_findGreatest (by omega : r ≤ t/2) hpart
  have hupp : r' ≤ t/2 := Nat.findGreatest_le _
  have hall : canPack r' := Nat.findGreatest_spec (by omega : r ≤ t/2) hpart
  obtain ⟨U,hU⟩ := Q.combine nw plus r' hall
  refine ⟨r',U,(2300+K)*rate t,by omega,by omega,by positivity,hsmall,le_rfl,
    hc.trans (Nat.cast_le.mpr hlow),?_⟩
  intro s
  obtain ⟨y,hy,hground⟩ := hcut s
  have hp' := hplus y
  simp_rw [hground] at hp'
  have h1 : ∑ e, Bundle.cutWeight G s (Q.label e) ≤ T.load s := by
    refine (Q.subset _ (by intro i; unfold Bundle.cutWeight incidence; split <;> simp)).trans ?_
    simp [Bundle.cutWeight,incidence,Pack.load]
  have h2 := mul_le_mul_of_nonneg_left hy hη
  have h3 := mul_le_mul_of_nonneg_right hη' (T.nonneg s)
  change _ ≤ _ / 2 + etaError t b * (y ⬝ᵥ y) at hp'
  linarith only [hU s,hp',h1,h2,h3,mul_nonneg (mul_nonneg hK hr) (T.nonneg s)]

end ThinTrees
