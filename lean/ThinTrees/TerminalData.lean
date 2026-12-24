module

public import ThinTrees.TerminalBlock

@[expose] public section

/-! # The scalar and grounded matrix blocks of the deletion problem -/

noncomputable section
namespace ThinTrees.Midpoint.SDP

open Matrix

variable {V E G B : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The center and radius computations use only these facts about the path.
The ground can be any position, in particular the last one. -/
structure Setup (P : Program V E G B) (g : V) : Prop where
  size : Fintype.card E ≤ Fintype.card V
  path_len : P.path.card + 1 ≤ Fintype.card V
  path : ∀ M : Matrix V V ℝ, Semi M → ∀ i j, M i j ≤ ∑ ij ∈ P.path, M ij.1 ij.2
  coeff : 1 ≤ P.C
  eps : P.ε ≤ 1/16

structure Variables (V E : Type*) where
  d : E → ℝ
  α : Alphas V

def Affine (σ : E → ℝ) (X : Variables V E) : Prop :=
  (∀ e, σ e ≠ 1 → X.d e = 0) ∧ ∀ t, ¬Distinct t → X.α t = 0

def slack (P : Program V E G B) (σ : E → ℝ) (X : Variables V E) :=
  primalSlack P (selected σ) X.d X.α

structure Primal (P : Program V E G B) (σ : E → ℝ) (X : Variables V E) : Prop where
  affine : Affine σ X
  lo : 0 ≤ X.d
  hi : X.d ≤ selected σ
  alpha : 0 ≤ X.α
  psd : slack P σ X ∈ cone V

def innerRadius (V : Type*) [Fintype V] := 1 / (200 * (Fintype.card V : ℝ)^6)

def outerRadius (P : Program V E G B) := 20 * (P.C+1) * (Fintype.card V : ℝ)^3

def center (σ : E → ℝ) : Variables V E where
  d e := 3/4 * selected σ e
  α t := if Distinct t then 1/(100 * (Fintype.card V : ℝ)^6) else 0

/-- Squared Frobenius distance, including both y and 1-y scalar blocks.
All omitted entries in the block-diagonal realization are identically zero. -/
def distanceSq (P : Program V E G B) (σ : E → ℝ) (g : V) (X Y : Variables V E) :=
  (∑ i, ∑ j, (ground g (slack P σ X) i j - ground g (slack P σ Y) i j)^2) +
    2 * (∑ e, (X.d e - Y.d e)^2) + ∑ t, (X.α t - Y.α t)^2

variable {P : Program V E G B} {g : V} {σ : E → ℝ} {X Y : Variables V E}

omit [Fintype E] in
theorem center_affine (σ : E → ℝ) : Affine σ (center (V := V) σ) := by
  constructor <;> intro i hi <;> simp [center, selected, hi]

omit [Fintype E] [DecidableEq V] in
theorem inner_pos (g : V) : 0 < innerRadius V := by
  have : Nonempty V := ⟨g⟩
  unfold innerRadius
  positivity

omit [Fintype E] [DecidableEq V] in
theorem inner_small (g : V) : innerRadius V ≤ 1/200 := by
  have : Nonempty V := ⟨g⟩
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  unfold innerRadius
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_pow₀ hn (n := 6)])

theorem distance_bounds (h : distanceSq P σ g X Y ≤ (innerRadius V)^2) :
    (∀ i j, |ground g (slack P σ X) i j - ground g (slack P σ Y) i j| ≤ innerRadius V) ∧
    (∀ e, |X.d e - Y.d e| ≤ innerRadius V) ∧
    (∀ t, |X.α t - Y.α t| ≤ innerRadius V) := by
  let f := fun i j => (ground g (slack P σ X) i j - ground g (slack P σ Y) i j)^2
  let y := fun e => (X.d e - Y.d e)^2
  let z := fun t => (X.α t - Y.α t)^2
  have hf (i j) : 0 ≤ f i j := sq_nonneg _
  have hy (e) : 0 ≤ y e := sq_nonneg _
  have hz (t) : 0 ≤ z t := sq_nonneg _
  have hr := inner_pos g
  have hs (i) : 0 ≤ ∑ j, f i j := Finset.sum_nonneg fun _ _ => hf _ _
  have h₁ : 0 ≤ ∑ i, ∑ j, f i j := Finset.sum_nonneg fun _ _ => hs _
  have h₂ : 0 ≤ ∑ e, y e := Finset.sum_nonneg fun _ _ => hy _
  have h₃ : 0 ≤ ∑ t, z t := Finset.sum_nonneg fun _ _ => hz _
  change (∑ i, ∑ j, f i j) + 2 * (∑ e, y e) + ∑ t, z t ≤ _ at h
  have aux (x : ℝ) (hx : x^2 ≤ innerRadius V ^ 2) : |x| ≤ innerRadius V := by
    simpa [abs_of_pos hr] using sq_le_sq.mp hx
  refine ⟨fun i j => aux _ ?_,fun e => aux _ ?_,fun t => aux _ ?_⟩
  · apply (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    apply (Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ i)).trans
    linarith only [h,h₂,h₃]
  · apply (Finset.single_le_sum (fun e _ => hy e) (Finset.mem_univ e)).trans
    linarith only [h,h₁,h₂,h₃]
  · apply (Finset.single_le_sum (fun t _ => hz t) (Finset.mem_univ t)).trans
    linarith only [h,h₁,h₂]

theorem primal_clip {d : E → ℝ} {α : Alphas V} (hd : 0 ≤ d) (hdw : d ≤ selected σ)
    (ha : 0 ≤ α) (hq : primalSlack P (selected σ) d α ∈ cone V) :
    Primal P σ ⟨d,clip α⟩ := by
  refine ⟨⟨?_,?_⟩,hd,hdw,?_,?_⟩
  · intro i hi
    exact le_antisymm ((hdw i).trans_eq (by simp [selected, hi])) (hd i)
  · intro t ht
    simp [clip,ht]
  · intro t
    change 0 ≤ clip α t
    unfold clip
    split
    · exact ha _
    exact le_rfl
  · intro x
    have ht := hq x
    simp only [slack,primalSlack,map_sub,map_sum,map_smul,smul_eq_mul] at ht ⊢
    exact ht.trans (sub_le_sub_left (Finset.sum_le_sum fun t _ => clip_test _ ha x t) _)

end ThinTrees.Midpoint.SDP
