module

public import ThinTrees.Trim
public import ThinTrees.FormResponse

@[expose] public section

/-! # Lemma 2.1 from the response oracle on a refined family -/

noncomputable section
namespace ThinTrees

open Matrix Filter
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def gamma (t : ℕ) := ⌈(t:ℝ)^(1/12:ℝ)⌉₊
def allowance (t : ℕ) := ⌈(t:ℝ)^(1/4:ℝ)⌉₊

def Pool.Responsive (P : Pool T) : Prop :=
  ∃ μ R : ℝ, 0 < μ ∧ 0 < R ∧
    Form.Responds (fun e => edgeForm G (P.label e)) (gamma t) (allowance t)
      μ R P.group ground T.load

def Pool.Averaged (P : Pool T) : Prop :=
  Form.Average (fun e => edgeForm G (P.label e)) (gamma t) (allowance t)
    P.group ground T.load

/-- What must be furnished by the refinement tests and the metric
response construction. The supplied rate r is the minimum over
the actual quotient rates. The cutoff and loss bound are uniform. -/
def ResponseConstruction : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ}, 0 < n → ∀ (G : Graph (n+1) m)
    (x : EdgeVec m), x ∈ G.poly → ∀ T : Pack G x t,
    ∃ (P : Pool T) (r : ℝ), (t:ℝ) - K*(t:ℝ)^(7/8:ℝ) ≤ r ∧ r ≤ t ∧
      P.Strength r ∧ P.Averaged

theorem allowance_bound (ht : 1 ≤ t) :
    (allowance t : ℝ) ≤ 2 * (t:ℝ)^(7/8:ℝ) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₁ := Real.one_le_rpow ht' (by norm_num : 0 ≤ (7/8:ℝ))
  have h₂ := Real.rpow_le_rpow_of_exponent_le ht' (by norm_num : (1/4:ℝ) ≤ 7/8)
  unfold allowance
  linarith only [h₁,h₂,Nat.ceil_lt_add_one
    (by positivity : 0 ≤ (t:ℝ)^(1/4:ℝ))]

theorem Pool.extract (P : Pool T) (h : P.Averaged)
    (nw : TreePackingTheorem) {b : ℕ} (hs : P.Strength (b + 2*(allowance t : ℝ))) :
    ∃ (Q : Bundle T b) (L : Matrix (Fin n) (Fin n) ℝ), IsRationalMatrix L ∧ Q.Controls L := by
  have hp (e : P.Edge) : (edgeForm G (P.label e)).PosSemidef := by
    simpa [edgeForm] using posSemidef_vecMulVec_self_star (Frame.edge G ℝ (P.label e))
  obtain ⟨L,keep,hrat,hL,hcut,hdom,hbad⟩ := h
  obtain ⟨Q,_,hQ⟩ := P.trim nw keep hbad hs
  refine ⟨Q,L,hrat,hL,hcut,fun e => ?_⟩
  obtain ⟨f,hf,heq⟩ := hQ e
  rw [heq]
  have hγ : (t:ℝ)^(1/12:ℝ) ≤ gamma t := Nat.le_ceil _
  have haux := (hp f).smul (show 0 ≤ (gamma t : ℝ)/2 - (t:ℝ)^(1/12:ℝ)/2 by linarith)
  have hh := (hdom f hf).add haux
  rw [sub_smul] at hh
  convert hh using 1
  abel

/-- With one vertex there are no nonempty trees, even when loops
are present. A family of zero quotients and the zero form suffice. -/
private theorem trivial_form {G : Graph (0+1) m} {x : EdgeVec m} (T : Pack G x t)
    (ht : 0 < t) :
    ∃ (Q : Bundle T t) (L : Matrix (Fin 0) (Fin 0) ℝ), IsRationalMatrix L ∧ Q.Controls L := by
  let Q : Bundle T t := {
    q := 0
    nv := Fin.elim0
    ne := Fin.elim0
    H := fun i => Fin.elim0 i
    label := fun e => Fin.elim0 e.1
    packed := fun i => Fin.elim0 i
    subset := by
      intro w hw
      rw [Fintype.sum_sigma]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hw e)
    glue := by
      intro U _
      let W := T ⟨0,ht⟩
      have hW : W.val = ∅ := Finset.card_eq_zero.mp (Frame.tree_card G W.property.1)
      exact ⟨W.val,W.property,by simp [hW]⟩
  }
  refine ⟨Q,0,fun i => Fin.elim0 i,Matrix.PosSemidef.zero,?_,?_⟩
  · intro s
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 22) (T.nonneg s)
  · intro e
    exact Fin.elim0 e.1

theorem auxiliary_of_responses (nw : TreePackingTheorem) (hc : ResponseConstruction) :
    AuxiliaryForm := by
  obtain ⟨K,hK,h⟩ := hc
  have hlarge : ∀ᶠ t : ℕ in atTop, (K+5)*rate t ≤ 1 := by
    exact (tendsto_const_nhds.mul rate_limit).eventually
      (ge_mem_nhds (show (K+5)*0 < 1 by norm_num))
  refine ⟨K+5,by positivity,?_⟩
  filter_upwards [h,hlarge,eventually_ge_atTop 1] with t hresp hsmall ht
  intro n m G x hx T
  cases n with
  | zero =>
    exact ⟨t,le_rfl,sub_le_self _ (by positivity),trivial_form T ht⟩
  | succ n =>
    obtain ⟨P,r,hr,hrt,hs,hP⟩ := hresp (by omega) G x hx T
    let a := (t:ℝ)^(7/8:ℝ)
    have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast ht) (by norm_num)
    have hbig : (K+5)*a ≤ (t:ℝ) := by
      refine (mul_le_mul_of_nonneg_left (rate_bounds ht).2.2.2.2 (by positivity : 0 ≤ K+5)).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hsmall
    have hB : (allowance t : ℝ) ≤ 2*a := allowance_bound ht
    have hlo : (t:ℝ)-K*a ≤ r := hr
    have hfloor : (⌊r⌋₊:ℝ) ≤ r := Nat.floor_le (by linarith)
    have hceil : r < (⌊r⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
    have hle : 2 * allowance t ≤ ⌊r⌋₊ := by
      exact_mod_cast (show 2 * (allowance t:ℝ) ≤ (⌊r⌋₊:ℝ) by linarith)
    let b := ⌊r⌋₊ - 2 * allowance t
    have hb : (b:ℝ) + 2 * allowance t = ⌊r⌋₊ := by
      unfold b
      rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat,sub_add_cancel]
    have hbt : (b:ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (allowance t)]
    refine ⟨b,Nat.cast_le.mp hbt,?_,P.extract hP nw ?_⟩
    · change (t:ℝ)-(K+5)*a ≤ b
      linarith
    · intro i k part hp
      exact (mul_le_mul_of_nonneg_right (hb.le.trans hfloor)
        (Nat.cast_nonneg k)).trans (hs i k part hp)

end ThinTrees
