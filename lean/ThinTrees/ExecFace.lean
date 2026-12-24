module

public import ThinTrees.ExecAttempt
public import ThinTrees.ExecSigning
public import ThinTrees.ExecOuterController

@[expose] public section

/-! # From the auxiliary quadratic form to face-preserving trees

On a successful trial sign the two families of vectors simultaneously
and transfer the positive labels to a subpacking. A failure makes the
current first tree final. No asymptotic cutoff enters the machine. -/

namespace ThinTrees.Runtime.Auxiliary
open Turing.MultiTapeTM ComputableInPolyTime Marginal FaceAlgorithm
open CostLP.IntegerCut.EK Filter Topology
open ExecSites (Signed encSigned signed)
open Face (trees Trees encTrees)

abbrev Builder := Point × Trees → Option Signed
abbrev encBuilder := encProd encPoint encTrees

def Spec (g : Builder) : Prop :=
  ∀ {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m},
  real z ∈ G.poly → 0 < n → ∀ T : Pack G (real z) t,
    let y := g (point G z,trees T)
    (y = none ∧ ¬ Refined.Favorable t) ∨
      ∃ A : Candidate T Refined.width, y = some (signed A.Q A.L) ∧ t ≤ 2*A.b ∧
        (Refined.Favorable t → (t:ℝ) - 205*(t:ℝ)^(7/8:ℝ) ≤ A.b)

def Large (g : Builder) (t : ℕ) : Prop :=
  ∀ {n m : ℕ} {G : Graph (n+1) m} {z : QVector m},
  real z ∈ G.poly → 0 < n → ∀ T : Pack G (real z) t,
    ∃ A : Candidate T Refined.width, g (point G z,trees T) = some (signed A.Q A.L) ∧
      (t:ℝ) - 205*(t:ℝ)^(7/8:ℝ) ≤ A.b

theorem auxiliary_form {g : Builder} (hs : Spec g) :
    ∀ᶠ t in atTop, Large g t := by
  filter_upwards [Refined.favorable] with t ht
  intro n m G z hz hn T
  rcases hs hz hn T with ⟨_,h⟩|⟨C,h,_,hb⟩
  · exact (h ht).elim
  exact ⟨C,h,hb ht⟩

variable (P : DenseLP.Machine) (U : UniformProgram) (S : Discrepancy.PolySigning) (g : Builder)

def attempt (x : Point × Trees) : Trees :=
  (g x).elim [] (fun a => ExecSigning.rotate P U S (a,x.2))

theorem attempt_time (ht : ComputableInPolyTime g encBuilder (encSilentOption encSigned)) :
    Outer.Fast (attempt P U S g) := by
  have h := fst encBuilder encSigned
  have hm := (ExecSigning.rotate_time P U S).comp ((snd encBuilder encSigned).prod h.snd')
  have hx := optionElimWithInput (body := fun (x : Point × Trees) (a : Signed) => ExecSigning.rotate P U S (a,x.2)) ht
    (const [] (encIn := encBuilder) (encOut := encTrees)) hm
  exact hx

theorem progress (hs : Spec g) (hlg : ∀ᶠ t in atTop, Large g t) :
    ∃ K, 1 ≤ K ∧ Outer.Good (attempt P U S g) K (2300+205) := by
  have hsmall : ∀ᶠ t : ℕ in atTop, (2300+205)*rate t ≤ 1/4 :=
    (tendsto_const_nhds.mul rate_limit).eventually (ge_mem_nhds
      (show ((2300+205):ℝ)*0 < 1/4 by norm_num))
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp (hlg.and hsmall)
  refine ⟨t₀+1,by omega,?_⟩
  intro n m t G z hz hn ht T
  by_cases h : t₀ + 1 < t
  · obtain ⟨hl,hu⟩ := h₀ t (by omega)
    obtain ⟨C,he,hb⟩ := hl hz hn T
    obtain ⟨V,hy,hp⟩ := ExecSigning.candidate P U S hz C
    exact Or.inr ⟨V,by rw [attempt,he,Option.elim_some,hy],fun _ => hp 205 (by norm_num) hb hu⟩
  rcases hs hz hn T with ⟨he,_⟩|⟨C,he,_⟩
  · exact Or.inl ⟨by rw [attempt,he,Option.elim_none],by omega⟩
  obtain ⟨V,hy,_⟩ := ExecSigning.candidate P U S hz C
  exact Or.inr ⟨V,by rw [attempt,he,Option.elim_some,hy],fun hv => (h hv).elim⟩

theorem face (hs : Spec g) (ht : ComputableInPolyTime g encBuilder (encSilentOption encSigned)) :
    ∃ Cf : ℝ, 0 < Cf ∧ RunsInPolyTime encPoint encBits (Outer.run U (attempt P U S g)) ∧
      Reduction.FaceCorrect Cf (Outer.run U (attempt P U S g)) := by
  obtain ⟨K,hK,hg⟩ := progress P U S g hs (auxiliary_form hs)
  exact Outer.face U _ hK (by norm_num : (0:ℝ) ≤ 2300+205) hg (attempt_time P U S g ht)

end ThinTrees.Runtime.Auxiliary
