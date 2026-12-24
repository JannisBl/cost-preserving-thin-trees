module

public import specialized_le_solomon.LocalSavings

@[expose] public section

/-! # Local potential drop

The old clusters on a simple chain pay for their own short edges by
the greedy spacing bound. Every cluster outside the chain contributes
its entire potential, which pays for at most one edge per other cluster.
Together these estimates give a drop for the union whenever the union
is linked. In particular there is no round-off loss per cluster. -/

noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical

namespace Local
variable {X I E : Type} {P : Space X} {b : Band P E}
  {c : I → Set X} {s p : Finset I} {m u : I → ℝ} {x y : X} {l : I}
  {F : Finset E} {R : ℝ}

theorem off_path (hs : ∀ i ∈ s, P.Small (c i) (4*b.μ))
    (hf : F ⊆ b.edges) (he : ∀ e ∈ F, b.a e ∈ cells s c ∧ b.b e ∈ cells s c)
    (hno : ∀ e ∈ F, ¬(b.a e ∈ cells p c ∧ b.b e ∈ cells p c)) :
    (F.card : ℝ) ≤ (s \ p).card * (s.card : ℝ) := by
  have h := count_cover F (s \ p) (fun i => F.filter fun e => ∃ j ∈ s, Ends b c e i j)
    (μ := 1) (Δ := s.card) (by norm_num) (fun e he' => by
      obtain ⟨⟨i,hi,ha⟩,j,hj,hb⟩ := he e he'
      by_cases hni : i ∈ p
      · have hnj : j ∉ p := fun h => hno e he' ⟨⟨i,hni,ha⟩,j,h,hb⟩
        exact ⟨j,mem_sdiff.mpr ⟨hj,hnj⟩,mem_filter.mpr ⟨he',i,hi,.inr ⟨hb,ha⟩⟩⟩
      · exact ⟨i,mem_sdiff.mpr ⟨hi,hni⟩,mem_filter.mpr ⟨he',j,hj,.inl ⟨ha,hb⟩⟩⟩)
    (fun i hi => by
      rw [mul_one, Nat.cast_le]
      exact incidence_card ((filter_subset ..).trans hf) (hs i (mem_sdiff.mp hi).1) hs
        (fun e he => (mem_filter.mp he).2))
  simpa using h

theorem mass_card {a : ℝ} (hm : ∀ i ∈ s, a ≤ m i) :
    s.card * a ≤ ∑ i ∈ s, m i := by
  simpa using (sum_le_sum hm)

theorem pair_bound (h : Chain b c m x p u l) (hp : p ⊆ s)
    (hm : ∀ i ∈ s, b.μ ≤ m i ∧ m i ≤ 4*b.μ)
    (hd : ∀ i ∈ s, P.Small (c i) (4*b.μ))
    (hy : y ∈ c l) (hxy : ¬P.near x y R)
    (hf : F ⊆ b.edges) (he : ∀ e ∈ F, b.a e ∈ cells s c ∧ b.b e ∈ cells s c) :
    F.card * b.μ^2 ≤ (s.card * b.μ) * ((∑ i ∈ s, m i) - R) := by
  let onPath (e : E) := b.a e ∈ cells p c ∧ b.b e ∈ cells p c
  have hon := h.on_path (fun i hi => hm i (hp hi)) (fun i hi => hd i (hp hi))
    hy hxy (F := F.filter onPath) ((filter_subset ..).trans hf)
    (fun e he' => (mem_filter.mp he').2)
  have hoff := off_path (p := p) hd (F := F.filter (fun e => ¬onPath e))
    ((filter_subset ..).trans hf) (fun e he' => he e (mem_filter.mp he').1)
    (fun e he' => (mem_filter.mp he').2)
  have hnear := (h.from_start _ h.last y hy).1
  rw [h.finish] at hnear
  have hlt := lt_of_not_ge (fun hle => hxy (P.mono hnear hle))
  have hcs : (s \ p).card * b.μ ≤ (∑ i ∈ s, m i) - ∑ i ∈ p, m i := by
    rw [← sum_sdiff_eq_sub hp]
    exact mass_card (fun i hi => (hm i (mem_sdiff.mp hi).1).1)
  have hp' : (p.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hp
  have h₁ := hon.trans (mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hlt.le))
  have h₂ : (F.filter (fun e => ¬onPath e)).card * b.μ ≤
      ((∑ i ∈ s, m i) - ∑ i ∈ p, m i) * s.card := (mul_le_mul_of_nonneg_right hoff b.pos.le).trans (by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg s.card))
  rw [← card_filter_add_card_filter_not onPath,Nat.cast_add,sq,← mul_assoc]
  apply le_trans _ (le_of_eq (show (s.card * ((∑ i ∈ p, m i) - R) +
      ((∑ i ∈ s, m i) - ∑ i ∈ p, m i) * s.card)*b.μ =
      s.card * b.μ * ((∑ i ∈ s, m i) - R) by ring))
  rw [add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) b.pos.le

end Local
open Local

/-- Local greedy charging estimate for the stretch near one case in
Le–Solomon, Section 12. The old mass of any linked set pays for all
its selected edges at a cost of twice that mass per squared mesh. -/
theorem local_bound {X I E : Type} {P : Space X} (b : Band P E) (s : Finset I)
    (c : I → Set X) (m : I → ℝ) (hc : Linked s c)
    (hm : ∀ i ∈ s, b.μ ≤ m i ∧ m i ≤ 4*b.μ) (hd : ∀ i ∈ s, P.Small (c i) (m i))
    (F : Finset E) (hf : F ⊆ b.edges)
    (he : ∀ e ∈ F, b.a e ∈ cells s c ∧ b.b e ∈ cells s c) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ ≤ (∑ i ∈ s, m i) ∧ P.Small (cells s c) ((∑ i ∈ s, m i) - Δ) ∧
      F.card * b.μ^2 ≤ 2 * (∑ i ∈ s, m i) * Δ := by
  have hc' := mass_card (s := s) (m := m) (fun i hi => (hm i hi).1)
  have hcard := mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) b.pos.le
  have hm0 := hcard.trans hc'
  rcases F.eq_empty_or_nonempty with rfl | hF
  · refine ⟨0, le_rfl, hm0, ?_, by simp⟩
    intro x hx y hy
    obtain ⟨l,hl,hyl⟩ := hy
    obtain ⟨p,hp,u,h⟩ := chain_to b hc hm hd hx hl
    have hnear := (h.from_start _ h.last y hyl).1
    rw [h.finish] at hnear
    rw [sub_zero]
    exact P.mono hnear (sum_le_sum_of_subset_of_nonneg hp
      (fun i hi _ => b.pos.le.trans (hm i hi).1))
  have hs : ∀ i ∈ s, P.Small (c i) (4*b.μ) :=
    fun i hi x hx y hy => P.mono (hd i hi x hx y hy) (hm i hi).2
  let M := ∑ i ∈ s, m i
  have hpos : 0 < (F.card : ℝ) * b.μ^2 :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr hF)) (pow_pos b.pos _)
  have hsize : F.card * b.μ^2 ≤ M^2 := by
    calc
      _ ≤ ((s.card : ℝ) * b.μ)^2 := by
        rw [mul_pow,sq (s.card : ℝ)]
        exact mul_le_mul_of_nonneg_right (edges_card hf hs he) (sq_nonneg _)
      _ ≤ M^2 := pow_le_pow_left₀ hcard hc' _
  have hM : 0 < M := by
    change 0 ≤ M at hm0
    nlinarith
  let Δ := F.card * b.μ^2 / (2*M)
  have hΔ : 0 < Δ := div_pos hpos (by positivity)
  have hid : 2*M*Δ = F.card * b.μ^2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨Δ,hΔ.le,?_,?_,hid.ge⟩
  · change Δ ≤ M
    nlinarith
  · intro x hx y hy
    obtain ⟨l,hl,hyl⟩ := hy
    obtain ⟨p,hp,u,h⟩ := chain_to b hc hm hd hx hl
    by_contra hno
    have hh := pair_bound h hp hm hs hyl hno hf he
    rw [sub_sub_cancel] at hh
    have hle : F.card * b.μ^2 ≤ M * Δ :=
      hh.trans (mul_le_mul_of_nonneg_right hc' hΔ.le)
    linarith

end ThinTrees.LS
