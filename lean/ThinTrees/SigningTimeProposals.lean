module

public import ThinTrees.SigningTimeRoutine

@[expose] public section

/-! # What a proposal implementation needs to prove

At large t the implementation need only return a controlled rational
form with b close to t. There is no assumption on the signed matrices,
the common packing, the resulting tree, or the cost of the iteration.
At smaller t it can fail or return any well-formed candidate.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm
open Filter Marginal PrizeAlgorithm

variable {n m τ : ℕ} {G : Graph (n+1) m} {B : ℝ} {width queries : ℕ → ℕ}

def Near (P : Proposals G width) (τ : ℕ) (B : ℝ) : Prop :=
  ∀ z hz t, τ < t → ∀ T : Pack G (real z) t, ∃ C : Candidate T width,
    P z hz t T = some C ∧ (t:ℝ) - B*(t:ℝ)^(7/8:ℝ) ≤ C.b

theorem Near.ready {P : Proposals G width} (h : Near P τ B) (hw : Time.Poly width)
    (queries : ℕ → ℕ) (hB : 0 ≤ B) {K : ℕ} (hk : τ ≤ K)
    (hs : ∀ t > K, (2300+B)*rate t ≤ 1/4) (z) (hz : real z ∈ G.poly) :
    (P z hz).Ready queries K (2300+B) := by
  intro t ht T
  obtain ⟨C,hc,hl⟩ := h z hz t (hk.trans_lt ht) T
  refine ⟨C,hc,hs t ht,fun O => ?_⟩
  exact Bundle.bounded_step hw C.control C.ht C.hb C.height C.hd (O.sign _ _)
    (C.solvers O) le_rfl O.ok hB C.hbt hl (hs t ht)

/-- Uniform cutoff for the analysis alone. No routine takes this number
as a stopping parameter. -/
theorem near_cutoff (hw : Time.Poly width) (queries : ℕ → ℕ) (τ : ℕ) (hB : 0 ≤ B) :
    ∃ K, 1 ≤ K ∧ ∀ {n m : ℕ} {G : Graph (n+1) m} (P : Proposals G width),
    Near P τ B → ∀ z hz, (P z hz).Ready queries K (2300+B) := by
  have hsmall : ∀ᶠ t : ℕ in atTop, (2300+B)*rate t ≤ 1/4 :=
    (tendsto_const_nhds.mul rate_limit).eventually (ge_mem_nhds
      (show (2300+B)*0 < 1/4 by norm_num))
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 hsmall
  refine ⟨t₀+τ+1,by omega,?_⟩
  intro n m G P hP
  exact hP.ready hw queries hB (by omega) (fun t ht => h₀ t (by omega))

/-- The data of a charged execution on every valid input. This definition
relates the total function used by the LPs to its actual guarded trace. -/
def Measured (D : Procedures G width queries) {Cf : ℝ} (F : FaceRoutine G Cf) :=
  ∀ z (hz : real z ∈ G.poly), F.run z = (D.evaluate hz).1 ∧
    Fintype.card (D.product z hz).InitialRecord ≤ 2*m*n ∧
    (D.evaluate hz).2.length ≤ Nat.log 2 m ∧
    D.charged hz ≤ faceBound width queries (n+1+m+Marginal.bits z)

theorem face_of_near (hw : Time.Poly width) (hj : Time.Poly queries) (τ : ℕ)
    (hB : 0 ≤ B) :
    Time.Poly (faceBound width queries) ∧
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ {n m : ℕ} {G : Graph (n+1) m} (P : Proposals G width),
    Near P τ B → ∀ (S : Solvers queries) (L : CostLP.CutRoutine m) (R : Products G)
      (_ : DecidablePred (fun z => real z ∈ G.poly)),
    ∃ F : FaceRoutine G Cf, Measured (Procedures.from_prep S L R P) F := by
  obtain ⟨K,hk,h⟩ := near_cutoff hw queries τ hB
  refine ⟨faceBound_poly hw hj,FaceAlgorithm.constant K (2300+B),
    FaceAlgorithm.constant_pos hk _,?_⟩
  intro n m G P hp S L R validInput
  have hd := h P hp
  have ha : 0 ≤ 2300+B := by positivity
  refine ⟨(Procedures.from_prep S L R P).routine validInput hk ha hd,fun z hz => ?_⟩
  obtain ⟨he,_,_,hrest⟩ := face_execution S L R P hw hj validInput hk ha hd z hz
  exact ⟨he,hrest⟩

/-- The mathematical existence statement supplies a proposal relation
with these exact requirements. Witness selection here is abstract, outside
the charged algorithm. -/
theorem near_exists (hf : SizedAuxiliary width) :
    ∃ τ B, 0 ≤ B ∧ ∀ {n m : ℕ} (G : Graph (n+1) m), ∃ P : Proposals G width, Near P τ B := by
  classical
  obtain ⟨B,hB,h⟩ := hf
  obtain ⟨τ,hτ⟩ := eventually_atTop.1 h
  -- The proposal is required only where t - B t^(7/8) is positive.
  have hsmall : ∀ᶠ t : ℕ in atTop, B*rate t ≤ 1/4 :=
    (tendsto_const_nhds.mul rate_limit).eventually (ge_mem_nhds
      (show B*0 < 1/4 by norm_num))
  obtain ⟨s,hs⟩ := eventually_atTop.1 hsmall
  refine ⟨τ+s,B,hB,?_⟩
  intro n m G
  let usable (z) (t) (T : Pack G (real z) t) := ∃ C : Candidate T width,
    (t:ℝ)-B*(t:ℝ)^(7/8:ℝ) ≤ C.b
  let P : Proposals G width := fun z _ t T =>
    if h : usable z t T then some h.choose else none
  refine ⟨P,?_⟩
  intro z hz t ht T
  obtain ⟨b,hbt,hl,Q,L,hd,hL,hc⟩ := hτ t (by omega) G _ hz T
  have ht' : 0 < t := by omega
  have hr := (rate_bounds ht').2.2.2.2
  have hpos : (0:ℝ) < t := by exact_mod_cast ht'
  have hb : 1 ≤ b := Nat.cast_pos.mp (show (0:ℝ) < b by
    linarith only [hl,hpos,mul_le_mul_of_nonneg_left hr hB,
      mul_le_mul_of_nonneg_right (hs t (by omega)) hpos.le])
  obtain ⟨L',rfl⟩ := Bundle.matrix_on_grid hL
  have hu : usable z t T := ⟨⟨b,hb,hbt,Q,hd,L',hL,hc⟩,hl⟩
  exact ⟨hu.choose,by simp [P,hu],hu.choose_spec⟩

/-- Existence version assembled through the same conditional theorem. -/
theorem face_controller (hw : Time.Poly width) (hj : Time.Poly queries)
    (hf : SizedAuxiliary width) :
    Time.Poly (faceBound width queries) ∧
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ {n m : ℕ} (G : Graph (n+1) m), ∃ P : Proposals G width,
    ∀ (S : Solvers queries) (L : CostLP.CutRoutine m) (R : Products G)
      (_ : DecidablePred (fun z => real z ∈ G.poly)),
    ∃ F : FaceRoutine G Cf, Measured (Procedures.from_prep S L R P) F := by
  obtain ⟨τ,B,hB,hP⟩ := near_exists hf
  obtain ⟨hpoly,Cf,hc,h⟩ := face_of_near hw hj τ hB
  refine ⟨hpoly,Cf,hc,?_⟩
  intro n m G
  obtain ⟨P,hp⟩ := hP G
  exact ⟨P,h P hp⟩

end ThinTrees.FaceAlgorithm
