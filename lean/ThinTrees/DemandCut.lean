module

public import ThinTrees.DemandLP

@[expose] public section

/-! # Testing a cut by coordinates 0, 1, and 1/2 -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

variable {n m t N : ℕ} (P : Site n m) (s : Fin (n+1) → Bool)

def deleted := if (P.omitted s).card = 1 then P.omitted s else ∅

lemma deleted_size : (deleted P s).card ≤ 1 := by unfold deleted; split <;> simp_all

def mixedSites := P.omitted s \ deleted P s

lemma mixed_cost : (t:ℝ) * (mixedSites P s).card = P.branchCost s t := by
  unfold mixedSites deleted branchCost
  by_cases h : (P.omitted s).card = 1
  · simp [h]
  by_cases h' : (P.omitted s).card = 0
  · simp [h']
  simp [h,show 2 ≤ (P.omitted s).card by omega]

def height (i : Fin (P.rank+1)) : ℝ :=
  if i ∈ P.pureSites s true then 1 else if i ∈ P.pureSites s false then 0 else 1/2

def cutMetric : Metric P :=
  ⟨fun i j ↦ |height P s i - height P s j|,incidence (P.links s),incidence (mixedSites P s)⟩

private lemma link_le (e : Fin P.ne) (he : e ∈ Metric.live P (deleted P s)) :
    (cutMetric P s).d (P.H.src e) (P.H.dst e) ≤
    (cutMetric P s).z e + ((cutMetric P s).p (P.H.src e) + (cutMetric P s).p (P.H.dst e))/2 := by
  obtain ⟨ha,hb⟩ := (mem_filter.mp he).2
  have h (i : Fin (P.rank+1)) (hi : i ∉ deleted P s) :
      incidence (mixedSites P s) i =
        if i ∈ P.pureSites s true ∨ i ∈ P.pureSites s false then 0 else 1 := by
    simp only [mixedSites,incidence,omitted,mem_sdiff,mem_compl,mem_union,hi,not_false_eq_true,
      and_true,ite_not]
  simp only [cutMetric,h _ ha,h _ hb,height]
  have hz : incidence (P.links s) e =
      if (P.H.src e ∈ P.pureSites s true ∧ P.H.dst e ∈ P.pureSites s false) ∨
        (P.H.src e ∈ P.pureSites s false ∧ P.H.dst e ∈ P.pureSites s true) then 1 else 0 := by
    simp only [incidence,links,between,mem_filter_univ]
  rw [hz]
  by_cases hx : P.H.src e ∈ P.pureSites s true <;>
    by_cases hy : P.H.dst e ∈ P.pureSites s true <;>
    by_cases hx' : P.H.src e ∈ P.pureSites s false <;>
    by_cases hy' : P.H.dst e ∈ P.pureSites s false <;>
    norm_num [hx,hy,hx',hy']

lemma cut_feasible : (cutMetric P s).Feasible (deleted P s) where
  nonneg _ _ := abs_nonneg _
  diag i := by simp [cutMetric]
  symm _ _ := abs_sub_comm _ _
  tri _ _ _ := abs_sub_le _ _ _
  znn e := by simp only [cutMetric,incidence]; split <;> norm_num
  pnn e := by simp only [cutMetric,incidence]; split <;> norm_num
  deletion h i := by
    have he : deleted P s = P.omitted s := by
      unfold deleted at *
      split at h <;> simp_all
    simp [cutMetric,mixedSites,he,incidence]
  link := link_le P s

lemma cut_cost : (cutMetric P s).cost (deleted P s) t ≤ P.crossings s + P.branchCost s t := by
  rw [Metric.cost, ← mixed_cost]
  simp only [cutMetric,incidence_sum,crossings]
  gcongr <;> exact inter_subset_left

variable {P}

def opposite (G : Graph (n+1) m) (M : Demand P N) (s : Fin (n+1) → Bool) (i : Fin N) : Prop :=
  let e := P.label (M.record (i,true))
  let f := P.label (M.record (i,false))
  s (G.src e) = s (G.dst e) ∧ s (G.src f) = s (G.dst f) ∧ s (G.src e) ≠ s (G.src f)

instance (G : Graph (n+1) m) (M : Demand P N) (s : Fin (n+1) → Bool) (i) :
    Decidable (M.opposite G s i) := by unfold opposite; infer_instance

def separated (G : Graph (n+1) m) (M : Demand P N) (s : Fin (n+1) → Bool) :=
  univ.filter fun i ↦ M.opposite G s i

variable {G : Graph (n+1) m} (M : Demand P N) (A : Tails P t)

lemma height_label (hc : P.Compatible G) (i) (b)
    (h : s (G.src (P.label (M.record (i,b)))) = s (G.dst (P.label (M.record (i,b)))))
    (hi : M.term A (deleted P s) i b ∉ mixedSites P s) :
    height P s (M.term A (deleted P s) i b) =
      if s (G.src (P.label (M.record (i,b)))) then 1 else 0 := by
  let e := M.record (i,b)
  let v := M.term A (deleted P s) i b
  have hp : v ∉ P.omitted s := fun hv ↦ hi (mem_sdiff.mpr
    ⟨hv,A.switch_alive (deleted_size _ _) e⟩)
  have hval (y) (hy : v ∈ P.pureSites s y) : s (G.src (P.label e)) = y := by
    have hf := (P.mem_pure s).mp hy
    change ∀ a ∈ P.bag (A.switch (deleted P s) e), s a = y at hf
    rcases A.switch_end (deleted P s) e with h'|h' <;> rw [h'] at hf
    · exact hf _ (hc e).1
    exact h.trans (hf _ (hc e).2)
  change height P s v = if s (G.src (P.label e)) then 1 else 0
  by_cases hy : v ∈ P.pureSites s true
  · simp [height,hy,hval _ hy]
  have hz : v ∈ P.pureSites s false := by
    by_contra hx
    exact hp (mem_compl.mpr fun h ↦ (mem_union.mp h).elim hy hx)
  simp [height,hy,hz,hval _ hz]

lemma count_length (hc : P.Compatible G) :
    ((M.separated G s).card : ℝ) ≤ (cutMetric P s).length (deleted P s) M A +
      (M.touch A (deleted P s) (mixedSites P s)).card := by
  let E := M.touch A (deleted P s) (mixedSites P s)
  let S := M.separated G s
  let L := fun i ↦ (cutMetric P s).d (M.term A (deleted P s) i true)
    (M.term A (deleted P s) i false)
  have h (i) (hi : i ∈ S \ E) : L i = 1 := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    have hop := (mem_filter.mp ha).2
    obtain ⟨h₁,h₂,h₃⟩ := hop
    have hnt := fun hx ↦ hb (mem_filter.mpr ⟨mem_univ _,Or.inl hx⟩)
    have hnf := fun hx ↦ hb (mem_filter.mpr ⟨mem_univ _,Or.inr hx⟩)
    simp only [L,cutMetric,height_label s M A hc i true h₁ hnt,height_label s M A hc i false h₂ hnf]
    split_ifs <;> norm_num <;> grind
  have hle : ((S \ E).card : ℝ) ≤ ∑ i, L i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S \ E))
      (fun _ _ _ ↦ abs_nonneg _ : ∀ i ∈ univ, i ∉ S \ E → 0 ≤ L i))
    exact le_of_eq (by rw [sum_congr rfl h]; simp)
  have hcard : (S.card:ℝ) ≤ (S \ E).card + (E.card:ℝ) := by
    exact_mod_cast (show S.card ≤ (S \ E).card + E.card by
      have := card_sdiff_add_card_inter S E
      have := card_le_card (inter_subset_right (s₁ := S) (s₂ := E))
      omega)
  exact hcard.trans (add_le_add hle le_rfl)

end ThinTrees.Site.Demand
