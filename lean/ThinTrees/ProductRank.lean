module

public import ThinTrees.Product

@[expose] public section

/-!
# Deriving the standard spanning tree polytope description

This supplies the background fact recalled in Section 2.1 using only the
integer tree packing theorem already invoked there. We sum rank constraints
over partition classes, pack at scale b with capacities rounded up, then
take the limit of the resulting convex combinations as b tends to infinity.
-/

noncomputable section
namespace ThinTrees
open Finset Filter Topology

variable {n m : ℕ} {G : Graph n m} {x : EdgeVec m}

theorem Graph.poly_mass (hn : 0 < n) (hx : x ∈ G.poly) :
    ∑ e, x e = (n : ℝ) - 1 := by
  cases n with
  | zero => omega
  | succ n =>
    let l := costMap (fun _ : Fin m => 1)
    have hsub : incidence '' G.trees ⊆ l ⁻¹' {(n : ℝ)} := by
      rintro _ ⟨T,ht,rfl⟩
      change cost (fun _ => 1) (incidence T) = (n : ℝ)
      simp [cost, incidence, Frame.tree_card G ht]
    have hh : cost (fun _ => 1) x = (n : ℝ) :=
      convexHull_min hsub ((convex_singleton (𝕜 := ℝ) (n : ℝ)).linear_preimage l) hx
    simpa [cost] using hh

theorem Graph.poly_rank (hn : 0 < n) (hx : x ∈ G.poly)
    (W : Finset (Fin n)) (hw : W.Nonempty) :
    ∑ e ∈ G.inside W, x e ≤ (W.card : ℝ) - 1 := by
  obtain ⟨P⟩ := Decomposition.split_exists hw
  have hc : (Wᶜ.card : ℝ) ≤ ∑ e ∈ (G.inside W)ᶜ, x e := by
    refine (G.partition_poly hx P.right P.right_onto).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ G.nonneg hx e
    intro e he
    apply mem_compl.mpr
    intro he'
    obtain ⟨hs,hd⟩ := Graph.mem_inside.mp he'
    exact (mem_filter.mp he).2 (((P.right_zero _).mpr hs).trans
      ((P.right_zero _).mpr hd).symm)
  have hw' : (W.card : ℝ) + Wᶜ.card = n := by
    exact_mod_cast (show W.card + Wᶜ.card = n by simp [card_add_card_compl])
  have h := sum_add_sum_compl (G.inside W) x
  linarith [Graph.poly_mass hn hx]

theorem Graph.partition_of_rank
    (ht : ∑ e, x e = (n : ℝ) - 1)
    (hr : ∀ W : Finset (Fin n), W.Nonempty → ∑ e ∈ G.inside W, x e ≤ (W.card : ℝ) - 1)
    {k : ℕ} (p : Fin n → Fin (k+1)) (hp : Function.Surjective p) :
    (k : ℝ) ≤ ∑ e ∈ G.crossing p, x e := by
  let W := fun i ↦ univ.filter (fun v ↦ p v = i)
  have hw (i) : (W i).Nonempty := by
    obtain ⟨v,hv⟩ := hp i
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have he (i) : G.inside (W i) = (G.crossing p)ᶜ.filter (fun e ↦ p (G.src e) = i) := by
    ext e
    simp [W, Graph.crossing]
    grind
  have hs : ∑ i, ((W i).card : ℝ) = n := by
    simpa [W] using sum_fiberwise univ p (fun _ ↦ (1 : ℝ))
  have h := sum_le_sum (s := univ) fun i _ ↦ hr (W i) (hw i)
  simp only [he, sum_fiberwise, sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one] at h
  linarith [sum_add_sum_compl (G.crossing p) x]

private theorem approx_of_rank (nw : TreePackingTheorem)
    (h0 : ∀ e, 0 ≤ x e) (ht : ∑ e, x e = (n : ℝ) - 1)
    (hr : ∀ W : Finset (Fin n), W.Nonempty → ∑ e ∈ G.inside W, x e ≤ (W.card : ℝ) - 1)
    (t : ℕ) : ∃ y ∈ G.poly, ∀ e, y e ≤ x e + 1 / ((t : ℝ)+1) := by
  let cap := fun e ↦ ⌈((t : ℝ) + 1) * x e⌉₊
  have hp (k) (p : Fin n → Fin (k+1)) (hs : Function.Surjective p) :
      (t+1) * k ≤ ∑ e ∈ G.crossing p, cap e := by
    have h : ((t : ℝ)+1) * k ≤ ∑ e ∈ G.crossing p, (cap e : ℝ) := by
      refine (mul_le_mul_of_nonneg_left (Graph.partition_of_rank ht hr p hs)
        (by positivity : (0:ℝ) ≤ (t:ℝ)+1)).trans ?_
      rw [Finset.mul_sum]
      exact sum_le_sum fun _ _ ↦ Nat.le_ceil _
    exact_mod_cast h
  obtain ⟨T, hT, hu⟩ := nw G cap (t+1) hp
  let w : Fin (t+1) → ℝ := fun _ ↦ 1 / ((t : ℝ)+1)
  have hw : ∑ i, w i = 1 := by simp [w]; field_simp
  let z := fun i ↦ incidence (T i)
  have hz (i) (_ : i ∈ univ) : z i ∈ G.poly := subset_convexHull ℝ _ ⟨_,hT i,rfl⟩
  refine ⟨_, G.poly_convex.sum_mem (fun i _ ↦ by unfold w; positivity) hw hz, fun e ↦ ?_⟩
  have he : ∑ i, z i e ≤ ((t : ℝ)+1) * x e + 1 := by
    have hcap : (cap e : ℝ) < ((t : ℝ)+1) * x e + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) (h0 e))
    refine le_trans ?_ hcap.le
    simpa [z, cast_mark] using (show ((∑ i, mark (T i) e : ℕ) : ℝ) ≤ cap e from by
      exact_mod_cast hu e)
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, w, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1 / ((t:ℝ)+1))).trans ?_
  exact le_of_eq (by field_simp)

theorem rank_of_packing (nw : TreePackingTheorem) : SpanningPolytopeDescription := by
  intro n m G hn x
  refine ⟨fun hx ↦ ⟨G.nonneg hx, Graph.poly_mass hn hx, Graph.poly_rank hn hx⟩, ?_⟩
  rintro ⟨h0,ht,hr⟩
  choose y hy hxy using approx_of_rank nw h0 ht hr
  obtain ⟨z, hz, φ, hφ, hlim⟩ := G.poly_compact.tendsto_subseq hy
  have hle (e) : z e ≤ x e := by
    have h₁ := (tendsto_pi_nhds.mp hlim e)
    have h₂ : Tendsto (fun t ↦ x e + 1 / ((φ t : ℝ) + 1)) atTop (𝓝 (x e)) := by
      simpa only [Function.comp_apply, add_zero] using (tendsto_const_nhds (x := x e)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto' h₁ h₂ fun t ↦ hxy (φ t) e
  have he : z = x := by
    ext e
    exact le_antisymm (hle e) (le_of_not_gt fun h ↦ by
      have hlt := sum_lt_sum (s := univ) (fun i _ ↦ hle i) ⟨e, mem_univ e,h⟩
      linarith [Graph.poly_mass hn hz])
  exact he ▸ hz

end ThinTrees
