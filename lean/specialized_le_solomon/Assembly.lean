module

public import specialized_le_solomon.Initial
public import specialized_le_solomon.Scales
public import specialized_le_solomon.Interface

@[expose] public section

/-! # The light-spanner estimate from the potential bound

Use the greedy certificates on a common space for all bins. The bin of
lower endpoint `L` compares the potentials at `L / 2^q` and `L`, so that
the charge telescopes in `sum_scales`. Finally add the spanning subgraph
itself to the selected edges and enlarge the absolute constant once.
-/

noncomputable section
namespace ThinTrees.LS

open Finset
open scoped Classical

variable {V E : Type} {G : Light.Network V E} {B F : Finset E}

/-- A ratio of at least `64 * 4096 / δ` permits the greedy gap at this
scale. The factor of two in rounding this ratio controls the charge. -/
private theorem bin_ratio {δ R L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hlo : 262144 / δ ≤ R) (hhi : R ≤ 2 * 262144 / δ) :
    64 * (4096 * L / R) ≤ δ * L ∧ L / (4096 * L / R) ≤ 128 / δ := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hlo
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hlo) hL.le]
  · rw [show L / (4096 * L / R) = R / 4096 by field_simp]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4096)]
    exact hhi.trans_eq (by ring)

private theorem bin_payment {δ χ L μ x y z : ℝ}
    (hδ : 0 < δ) (hχ : 1 ≤ χ) (hL : 0 < L) (hμ : 0 < μ) (hr : L/μ ≤ 128/δ)
    (hz : 0 ≤ z)
    (h : z ≤ 10000000000 * (χ * (L/μ) + (L/μ)^2) * (x - y + 4097 * L)) :
    z ≤ 100000000000000000000 * (χ/δ + 1/δ^2) * (x/4097 - y/4097 + L) := by
  have hd : 0 ≤ x - y + 4097 * L := nonneg_of_mul_nonneg_right (hz.trans h) (by positivity)
  have hc : 10000000000 * (χ * (L/μ) + (L/μ)^2) * 4097 ≤
      100000000000000000000 * (χ/δ + 1/δ^2) := by
    calc
      _ ≤ 10000000000 * (χ * (128/δ) + (128/δ)^2) * 4097 := by gcongr
      _ = 10000000000 * (128 * (χ/δ) + 128^2 * (1/δ^2)) * 4097 := by ring
      _ ≤ _ := by linarith only [show 0 ≤ χ/δ by positivity, show 0 ≤ 1/δ^2 by positivity]
  linarith only [h, mul_le_mul_of_nonneg_right hc hd]

private theorem charge (h : ScaleProof) {X : Type} {P : Space X} (Y : Set X)
    (ht : Tiny P Y) (b : Band P E)
    (hy : ∀ e ∈ b.edges, b.a e ∈ Y ∧ b.b e ∈ Y)
    {δ R : ℝ} (hδ : 0 < δ) (hlo : 262144 / δ ≤ R) (hhi : R ≤ 2 * 262144 / δ)
    (hm : b.μ = 4096 * b.L / R) :
    (∑ e ∈ b.edges, b.w e) ≤ 100000000000000000000 * (b.χ/δ + 1/δ^2) *
      (potential P Y (b.L/R) / 4097 - potential P Y b.L / 4097 + b.L) := by
  have hL : 0 < b.L := lt_of_lt_of_le (mul_pos (by norm_num) b.pos) b.ratio
  have hratio : b.L / b.μ ≤ 128 / δ := by
    rw [hm]
    exact (bin_ratio hδ hL hlo hhi).2
  have hz := sum_nonneg (s := b.edges) (f := b.w) (fun e he => hL.le.trans (b.wt e he).1)
  apply bin_payment hδ b.one hL b.pos hratio hz
  simpa only [show b.μ / 4096 = b.L / R by rw [hm]; ring] using h.step Y ht b hy

private theorem with_base {D χ δ : ℝ} (hs : G.Simple) (hb : G.Spanning B)
    (hχ : 1 ≤ χ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hf : (∑ e ∈ F, G.weight e) ≤
      D * (χ/δ + 1/δ^2) * Real.log (2/δ) * (∑ e ∈ B, G.weight e)) :
    (∑ e ∈ B ∪ F, G.weight e) ≤
      Chords.Data.lightness (D+1) 1 χ δ * (∑ e ∈ B, G.weight e) := by
  have hlog : 1 ≤ Real.log (2 / δ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 2)
      (show (2:ℝ)^2 ≤ 2 / δ by rw [le_div_iff₀ hδ]; linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hfactor : 1 ≤ (χ/δ + 1/δ^2) * Real.log (2/δ) :=
    one_le_mul_of_one_le_of_one_le
      (((one_le_div hδ).mpr (by linarith : δ ≤ χ)).trans (le_add_of_nonneg_right (by positivity))) hlog
  have hn : ∀ e ∈ B, 0 ≤ G.weight e := fun _ he => (hs.positive _ (hb.1 he)).le
  have hu := sum_union_inter (s₁ := B) (s₂ := F) (f := G.weight)
  have hi : 0 ≤ ∑ e ∈ B ∩ F, G.weight e := sum_nonneg fun _ he => hn _ (mem_inter.mp he).1
  unfold Chords.Data.lightness
  rw [pow_one]
  linarith only [hu, hi, hf, mul_le_mul_of_nonneg_right hfactor (sum_nonneg hn)]

private theorem empty_route {a b : V} {r : ℝ} (p : G.Route ∅ a b r) : a = b := by
  cases p with
  | nil => rfl
  | cons he _ _ => exact (notMem_empty _ he).elim

/-- The sparse oracle keeping all source edges gives the required
existence statement, with one power of the logarithm. -/
theorem of_scale (h : ScaleProof) : LightSpanner := by
  obtain ⟨D, hD, scales⟩ := sum_scales
    (by norm_num : (1:ℝ) ≤ 100000000000000000000) (by norm_num : (1:ℝ) ≤ 262144)
  refine ⟨D+1, 1, by linarith, ?_⟩
  intro V E G hs B hb δ χ hδ hsmall hχ hsource
  have hd : δ ≤ (D+1)*δ := le_mul_of_one_le_left hδ.le (by linarith)
  have hδ' := hd.trans_lt hsmall
  have src : G.Sources δ χ := by
    intro L hL r hr C hc
    apply hsource L hL r hr C
    intro i u hu v hv
    obtain ⟨s, p, hlen⟩ := hc i u hu v hv
    exact ⟨s, p, hlen.trans (mul_le_mul_of_nonneg_right hd hL.le)⟩
  rcases B.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro e he
    obtain ⟨hu, hv⟩ := hs.ends e he
    obtain ⟨_, p⟩ := hb.2 _ hu _ hv
    exact (hs.loopless e he (empty_route p)).elim
  obtain ⟨F, g, rank, hF, hw, hgap, hlip, hbefore, hinj, hpath⟩ := greedy hs hb hδ
  refine ⟨B ∪ F, union_subset hb.1 hF, ?_, ?_⟩
  · let W := ∑ e ∈ B, G.weight e
    have hW : 0 < W := sum_pos (fun _ he => hs.positive _ (hb.1 he)) hne
    let P := Profile.space G F
    let Y := Profile.pos g '' (G.vertices : Set V)
    have hinit : Initial P Y W := by
      intro T ht
      obtain ⟨I, s, c, m, hn, hc, hne', hm, hd', hcover, hsum⟩ :=
        Profile.initial hs hb hlip hne T ht
      refine ⟨I,s,c,m,hn,hc,hne',hm,hd',?_,hsum⟩
      rintro _ ⟨v,hv,rfl⟩
      exact hcover v hv
    obtain ⟨q,hlo,hhi,hsum⟩ := scales δ hδ hδ'
    apply with_base hs hb hχ hδ hδ'
    refine hsum F G.weight W χ (fun s => potential P Y s / 4097) hW hχ ?_ ?_ ?_
    · exact fun e he => ⟨hs.positive e (hF he), (hw e he).trans (by change W ≤ 2*W; linarith)⟩
    · intro s hs' hsw
      obtain ⟨hp, hp'⟩ := h.pot Y W hinit s hs'
      exact ⟨div_nonneg hp (by norm_num), by linarith only [hp', hsw, hW]⟩
    · intro L hL _
      let μ := 4096 * L / 2^q
      have hμ : 0 < μ := by unfold μ; positivity
      let b := Profile.band hs hb hF hgap hbefore hinj src hχ hδ hδ' hL hμ
        (bin_ratio hδ hL hlo hhi).1
      refine charge h Y ⟨W,hinit⟩ b ?_ hδ hlo hhi rfl
      intro e he
      obtain ⟨hu, hv⟩ := hs.ends e (hF (mem_filter.mp he).1)
      exact ⟨⟨G.src e, hu, rfl⟩, ⟨G.dst e, hv, rfl⟩⟩
  · intro e he
    obtain ⟨s, p, hlen⟩ := hpath e he
    exact ⟨s,p,hlen.trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hd 1) (hs.positive e he).le)⟩

end ThinTrees.LS
