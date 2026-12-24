module

public import ThinTrees.DemandRadius

@[expose] public section

/-! # Enumerating radius intervals

We include all endpoints and the midpoints of pairs of endpoints.
This includes a representative of every open interval between adjacent
endpoints without imposing a tie-breaking rule on equal thresholds.
-/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

def representatives (S : Finset ℝ) :=
  S ∪ (S ×ˢ S).image (fun p ↦ (p.1+p.2)/2)

theorem representatives_size (S : Finset ℝ) :
    (representatives S).card ≤ S.card + S.card * S.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans (card_product _ _).le

lemma represent {S : Finset ℝ} {r R : ℝ} (ha : R ∈ S) (hb : 2*R ∈ S)
    (hr : r ∈ Set.Icc R (2*R)) :
    ∃ u ∈ representatives S, u ∈ Set.Icc R (2*R) ∧
      ∀ q ∈ S, (q ≤ r ↔ q ≤ u) ∧ (r ≤ q ↔ u ≤ q) := by
  by_cases h : r ∈ S
  · exact ⟨r,mem_union_left _ h,hr,by simp⟩
  let U := S.filter (· ≤ r)
  let V := S.filter (r ≤ ·)
  obtain ⟨a,ha',hm⟩ := exists_max_image U id ⟨R,mem_filter.mpr ⟨ha,hr.1⟩⟩
  obtain ⟨b,hb',hn⟩ := exists_min_image V id ⟨2*R,mem_filter.mpr ⟨hb,hr.2⟩⟩
  obtain ⟨ha',har⟩ := mem_filter.mp ha'
  obtain ⟨hb',hbr⟩ := mem_filter.mp hb'
  have h1 : R ≤ a := hm _ (mem_filter.mpr ⟨ha,hr.1⟩)
  have h2 : b ≤ 2*R := hn _ (mem_filter.mpr ⟨hb,hr.2⟩)
  have h3 : a < r := har.lt_of_ne fun he ↦ h (he ▸ ha')
  refine ⟨(a+b)/2,mem_union_right _ (mem_image.mpr
    ⟨(a,b),mem_product.mpr ⟨ha',hb'⟩,rfl⟩),⟨by linarith,by linarith⟩,?_⟩
  intro q hq
  rcases lt_or_gt_of_ne (show q ≠ r from fun he ↦ h (he ▸ hq)) with hlt|hgt
  · have hq' : q ≤ a := hm _ (mem_filter.mpr ⟨hq,hlt.le⟩)
    exact ⟨iff_of_true hlt.le (by linarith),iff_of_false hlt.not_ge (by linarith)⟩
  have hq' : b ≤ q := hn _ (mem_filter.mpr ⟨hq,hgt.le⟩)
  exact ⟨iff_of_false hgt.not_ge (by linarith),iff_of_true hgt.le (by linarith)⟩

namespace Metric

variable {n m t N : ℕ} {P : Site n m} {D : Finset (Fin (P.rank+1))}
  (L : Metric P) (C : Finset (Fin (P.rank+1))) (R : ℝ)

def points :=
  insert R (insert (2*R)
    (((univ ×ˢ C).image fun p ↦ L.low p.1 p.2) ∪
     ((univ ×ˢ C).image fun p ↦ L.high p.1 p.2)))

def candidates :=
  (representatives (L.points C R)).filter fun r ↦ R ≤ r ∧ r ≤ 2*R

theorem candidates_size (hC : C.card ≤ 2*N) :
    let k := 2 + 4*(P.rank+1)*N
    (L.candidates C R).card ≤ k + k*k := by
  intro k
  let F : Finset (Fin (P.rank+1) × Fin (P.rank+1)) := univ ×ˢ C
  have hF : F.card ≤ (P.rank+1)*(2*N) := by
    rw [show F = univ ×ˢ C from rfl,card_product,card_univ,Fintype.card_fin]
    gcongr
  have hsize : (L.points C R).card ≤ k := by
    have himg : (F.image (fun p ↦ L.low p.1 p.2) ∪ F.image (fun p ↦ L.high p.1 p.2)).card
        ≤ F.card + F.card := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    unfold points
    refine (card_insert_le _ _).trans (le_trans (Nat.add_le_add_right (card_insert_le _ _) 1) ?_)
    refine (Nat.add_le_add_right (Nat.add_le_add_right himg 1) 1).trans ?_
    unfold k
    nlinarith only [hF]
  exact (card_filter_le _ _).trans ((representatives_size _).trans
    (Nat.add_le_add hsize (Nat.mul_le_mul hsize hsize)))

lemma bill_represented {r : ℝ} (hr : r ∈ Set.Icc R (2*R)) :
    ∃ u ∈ L.candidates C R, L.bill C D t u = L.bill C D t r := by
  obtain ⟨u,hu,ht,hiff⟩ := represent (S := L.points C R)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hr
  have lo (i c) (hc : c ∈ C) : L.low i c ∈ L.points C R :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨(i,c),mem_product.mpr ⟨mem_univ _,hc⟩,rfl⟩)))
  have hi (i c) (hc : c ∈ C) : L.high i c ∈ L.points C R :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨(i,c),mem_product.mpr ⟨mem_univ _,hc⟩,rfl⟩)))
  refine ⟨u,mem_filter.mpr ⟨hu,ht⟩,?_⟩
  have hwindow (W : Window (P.rank+1))
      (h₁ : ∀ c ∈ C, W.lower c ∈ L.points C R) (h₂ : ∀ c ∈ C, W.upper c ∈ L.points C R) :
      W.charge C u = W.charge C r := by
    refine sum_congr rfl fun c hc ↦ ?_
    simp only [Set.indicator,Set.mem_Icc,(hiff _ (h₁ c hc)).1,(hiff _ (h₂ c hc)).2]
  unfold bill
  refine congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ ?_) (congrArg ((t:ℝ) * ·)
    (sum_congr rfl fun i _ ↦ hwindow (L.siteWindow i) (lo i) (hi i)))
  refine hwindow _ (fun c hc ↦ ?_) (fun c hc ↦ ?_)
  · simp only [edgeWindow,min_def]; split <;> exact hi _ _ hc
  simp only [edgeWindow,max_def]; split <;> exact lo _ _ hc

variable {L C R}

theorem Feasible.grid_radius (h : L.Feasible D) (hR : 0 < R)
    (hN : 0 < N) (hC : C.card ≤ 2*N) (hsmall : L.cost D t < factor t N) :
    ∃ r ∈ L.candidates C R, r ∈ Set.Icc R (2*R) ∧
      (∀ u ∈ L.candidates C R, L.bill C D t r ≤ L.bill C D t u) ∧
      L.bill C D t r < H (2*N) * factor t N / R := by
  obtain ⟨r,hr,hb⟩ := h.radius C hR hN hC hsmall
  obtain ⟨u,hu,he⟩ := L.bill_represented (D := D) (t := t) C R hr
  obtain ⟨v,hv,hmin⟩ := exists_min_image _ (L.bill C D t) ⟨u,hu⟩
  exact ⟨v,hv,(mem_filter.mp hv).2,hmin,((hmin u hu).trans he.le).trans_lt hb⟩

end Metric
end ThinTrees.Site.Demand
