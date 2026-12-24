module

public import ThinTrees.Density
public import ThinTrees.Prize

@[expose] public section

/-! # Real inputs in the prize theorem

Use a common rational approximation of the two polytopes and their
coordinate inequalities. Choose rational accuracies below η. Restrict
to a subsequence on which the output is constant before taking either
the prize limit or the cut limits.
-/

noncomputable section
namespace ThinTrees
open Filter Topology Density

private theorem accuracy_below (η : ℝ) :
    ∃ q : ℕ → ℚ, (∀ j, (q j:ℝ) < η) ∧ Tendsto (fun j => (q j:ℝ)) atTop (𝓝 η) := by
  choose q hq hq' using fun j : ℕ =>
    exists_rat_btwn (show η - 1 / (j+1:ℝ) < η from sub_lt_self _ (by positivity))
  have ht : Tendsto (fun j : ℕ => η - 1 / (j+1:ℝ)) atTop (𝓝 η) := by
    simpa using (tendsto_const_nhds (x := η)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨q,hq',tendsto_of_tendsto_of_tendsto_of_le_of_le ht
    (tendsto_const_nhds (x := η)) (fun j => (hq j).le) (fun j => (hq' j).le)⟩

private theorem convex_data {n m : ℕ} {G : Graph n m} {B : Set (Finset (Fin m))}
    {x d p : EdgeVec m} (hx : x ∈ G.poly) (hi : d ∈ independencePoly B)
    (hd : ∀ i, 0 ≤ d i) (hdx : ∀ i, d i ≤ x i) (hp : ∀ i, 0 ≤ p i)
    (P : Projection) :
    ∀ᶠ j in atTop,
      P.approx x j ∈ G.poly ∧ P.approx d j ∈ independencePoly B ∧
      (∀ i, 0 ≤ P.approx d j i) ∧ (∀ i, P.approx d j i ≤ P.approx x j i) ∧
      (∀ i, 0 ≤ P.approx p j i) := by
  have hdn : ∀ᶠ j in atTop, ∀ i, 0 ≤ P.approx d j i :=
    eventually_all.mpr fun i => P.nonneg (hd i)
  have hpn : ∀ᶠ j in atTop, ∀ i, 0 ≤ P.approx p j i :=
    eventually_all.mpr fun i => P.nonneg (hp i)
  exact (P.mem_hull hx).and ((P.mem_hull hi).and (hdn.and ((P.ordered hdx).and hpn)))

theorem prize_limit {K : ℝ} (hr : ∀ η : ℚ, 0 < η → η < 1 → RationalPrizeAt η (K/(η:ℝ)^20)) :
    ∀ η : ℝ, 0 < η → η < 1 → PrizeAt η (K/η^20) := by
  intro η he hu n m hn G x hx B hb hex d hd hdx hi p hp
  obtain ⟨P⟩ := exists_projection
  obtain ⟨q,hq,hlim⟩ := accuracy_below η
  have hdata := (convex_data hx hi hd hdx hp P).and (hlim.eventually_const_lt he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hdata
  have solve (j : ℕ) :
      ∃ I ∈ independentSets B,
        (1 - (q (N+j):ℝ)) * cost (P.approx p (N+j)) (P.approx d (N+j)) ≤
          cost (P.approx p (N+j)) (incidence I) ∧
        G.Thin (K/(q (N+j):ℝ)^20) (P.approx x (N+j)) I := by
    obtain ⟨⟨hx',hi',hd',hdx',hp'⟩,he'⟩ := hN (N+j) (Nat.le_add_right _ _)
    exact hr _ (by exact_mod_cast he') (by exact_mod_cast (hq (N+j)).trans hu)
      hn G _ (P.rational _ _) hx' B hb hex _ (P.rational _ _) hd' hdx' hi'
      _ (P.rational _ _) hp'
  choose I hI hpr hthin using solve
  obtain ⟨T,φ,hφ,hT⟩ := constant_subseq I
  let ψ := fun j => N + φ j
  have hψ : Tendsto ψ atTop atTop :=
    (show StrictMono ψ from fun _ _ h => Nat.add_lt_add_left (hφ h) _).tendsto_atTop
  have hη : Tendsto (fun j => (q (ψ j):ℝ)) atTop (𝓝 η) := hlim.comp hψ
  have hv (v : EdgeVec m) (i : Fin m) :
      Tendsto (fun j => P.approx v (ψ j) i) atTop (𝓝 (v i)) :=
    (P.lim (v i)).comp hψ
  have hpv : Tendsto (fun j => cost (P.approx p (ψ j)) (P.approx d (ψ j)))
      atTop (𝓝 (cost p d)) :=
    tendsto_finsetSum _ fun i _ => (hv p i).mul (hv d i)
  have hpT : Tendsto (fun j => cost (P.approx p (ψ j)) (incidence T))
      atTop (𝓝 (cost p (incidence T))) :=
    tendsto_finsetSum _ fun i _ => (hv p i).mul tendsto_const_nhds
  refine ⟨T,hT 0 ▸ hI (φ 0),?_,?_⟩
  · refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub hη).mul hpv) hpT fun j => ?_
    exact hT j ▸ hpr (φ j)
  intro s hs
  have hC : Tendsto (fun j => K/(q (ψ j):ℝ)^20) atTop (𝓝 (K/η^20)) :=
    tendsto_const_nhds.div (hη.pow 20) (by positivity)
  have hm : Tendsto (fun j => ∑ i ∈ G.cut s, P.approx x (ψ j) i)
      atTop (𝓝 (∑ i ∈ G.cut s, x i)) :=
    tendsto_finsetSum _ fun i _ => hv x i
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (hC.mul hm) fun j => ?_
  exact hT j ▸ hthin (φ j) s hs

theorem prize_via_limit (hp : RationalPrizeForest) : PrizeForest := by
  obtain ⟨K,hK,h⟩ := hp
  exact ⟨K,hK,prize_limit h⟩

end ThinTrees
