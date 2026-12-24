module

public import ThinTrees.MarkedSum

@[expose] public section

/-! # Section 2.5, the marked-edge packing estimate -/

noncomputable section
namespace ThinTrees.Marked.Instance

variable {I F V : Type} [Fintype I] [DecidableEq I] [DecidableEq F] {M : Instance I F V}

namespace Groups

variable (G : Groups M)

/-- Drop the marks below R/n, keeping the original group size n. -/
def keep : Finset I := Finset.univ.filter fun i =>
  i ∈ G.big (M.color i) ∧ G.R i ≤ (G.group (M.color i) (G.R i)).card * M.r i

def charges [Fintype F] : ℝ := ∑ f, ∑ R ∈ G.radii f, G.charge f R

theorem drop_group (h : M.Geometry) {f : F} {R : ℝ} (hr : R ∈ G.radii f) :
    (∑ i ∈ G.group f R, M.r i) ≤
      G.charge f R + ∑ i ∈ G.group f R, if i ∈ G.keep then M.r i else 0 := by
  have hR := (G.R_info h hr).1
  have hn : (0:ℝ) < (G.group f R).card := by exact_mod_cast Finset.card_pos.mpr (G.member hr)
  have hle : R ≤ G.charge f R := le_mul_of_one_le_right hR.le
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  calc
    _ ≤ ∑ i ∈ G.group f R, (R / (G.group f R).card + if i ∈ G.keep then M.r i else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      split
      · exact le_add_of_nonneg_left (by positivity)
      · rename_i hmiss
        rw [add_zero, le_div_iff₀ hn]
        obtain ⟨hbig, heq⟩ := Finset.mem_filter.mp hi
        have hc := (Finset.mem_filter.mp (G.sub f (Finset.mem_filter.mp hbig).1)).2
        by_contra! hlt
        apply hmiss
        rw [keep, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hc]; exact hbig,
          by rw [hc, heq, mul_comm]; exact hlt.le⟩
    _ ≤ _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
                exact add_le_add hle le_rfl

theorem drop_color (h : M.Geometry) (f : F) :
    ∑ i ∈ M.fiber f, M.r i ≤ 5 * M.maximum f +
      2 * ((∑ R ∈ G.radii f, G.charge f R) +
        ∑ i ∈ M.fiber f, if i ∈ G.keep then M.r i else 0) := by
  have hmap : ∀ i ∈ G.big f, G.R i ∈ G.radii f := fun i hi => Finset.mem_image_of_mem _ hi
  have hh := Finset.sum_le_sum (s := G.radii f) fun _ hr => G.drop_group h hr
  rw [Finset.sum_add_distrib] at hh
  unfold group at hh
  rw [Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_fiberwise_of_maps_to hmap] at hh
  have hsub : G.big f ⊆ M.fiber f := (Finset.filter_subset _ _).trans (G.sub f)
  have hkeep := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => if i ∈ G.keep then M.r i else 0) hsub
    (by intro i _ _; split; exact (h.r_pos i).le; exact le_rfl)
  linarith only [G.total h f, G.discard h f, hkeep, hh]

variable [Fintype F]

theorem reduction (h : M.Geometry) :
    ∑ i, M.r i ≤ 5 * M.W + 2 * (G.charges + ∑ i ∈ G.keep, M.r i) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun f _ => G.drop_color h f
  unfold fiber at hh
  rw [Finset.sum_fiberwise, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_fiberwise, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at hh
  exact hh

theorem charge_bound (h : M.Geometry) {z : I → I → ℝ}
    (hg : 3 / 32 * M.κ * (∑ f, G.budget f) ≤ M.form z M.d) :
    G.charges ≤ (128 * logConstant / 3) * (M.form z M.d / M.κ) := by
  have hk := h.κ_pos
  have hl : 0 < logConstant := by unfold logConstant; positivity
  have hh := Finset.sum_le_sum (s := Finset.univ) fun f _ => G.group_sum h f
  rw [← Finset.mul_sum] at hh
  refine hh.trans ?_
  field_simp
  linarith

end Groups

variable [Fintype F]

/-- Deduce the stated estimate once the ball packing inside the groups is
bounded by K times the two charges. Only the pair-test branch builds Z. -/
theorem selected_estimate (h : M.Geometry) (ht : h.selection.Passes)
    {K : ℝ} (hk : 0 ≤ K) (hpack : ∀ G : Groups M,
      ∑ i ∈ G.keep, M.r i ≤ K * (M.D / M.κ + G.charges)) :
    let z := M.demand h.selection.S h.selection.g
    M.Certificate z ∧
      ∑ i, M.r i ≤ (5 + 2*K + 2*(1+K)*(128*logConstant/3)) *
        (M.W + (M.D + M.form z M.d) / M.κ) := by
  let G := h.selection.groups
  let z := M.demand h.selection.S h.selection.g
  obtain ⟨hc,hg⟩ := h.selection.selected_certificate h ht
  refine ⟨hc, ?_⟩
  have hW : 0 ≤ M.W := Finset.sum_nonneg fun f _ => h.maximum_nn f
  have hd := div_nonneg h.D_nonneg h.κ_pos.le
  have hz := div_nonneg hc.gain h.κ_pos.le
  have hl : 0 ≤ 128 * logConstant / 3 := by unfold logConstant; positivity
  have hmul : 0 ≤ 2 * (1+K) * (128 * logConstant / 3) := by positivity
  rw [add_div]
  have hsmall : ∑ i, M.r i ≤ 5 * M.W + 2*K * (M.D / M.κ) +
      2*(1+K)*(128*logConstant/3) * (M.form z M.d / M.κ) := by
    linarith only [G.reduction h, hpack G,
      mul_le_mul_of_nonneg_left (G.charge_bound h hg) (show 0 ≤ 1+K by positivity)]
  refine hsmall.trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add (by gcongr; linarith) (by gcongr; linarith))
    (by gcongr; linarith)

theorem marked_of_ball_packing (h : M.Geometry) (ht : h.selection.Passes)
    {K : ℝ} (hk : 0 ≤ K) (hpack : ∀ G : Groups M,
      ∑ i ∈ G.keep, M.r i ≤ K * (M.D / M.κ + G.charges)) :
    ∃ z, M.Certificate z ∧
      ∑ i, M.r i ≤ (5 + 2*K + 2*(1+K)*(128*logConstant/3)) *
        (M.W + (M.D + M.form z M.d) / M.κ) := by
  exact ⟨_,selected_estimate h ht hk hpack⟩

end ThinTrees.Marked.Instance
