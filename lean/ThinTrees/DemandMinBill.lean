module

public import ThinTrees.DemandChoose

@[expose] public section

/-! # Rational minimization of the radius bill

Use every window endpoint and every pair midpoint in the required range.
A tie goes to the smallest radius. The harmonic bound is used only in the
correctness proof.
-/

namespace ThinTrees.Site.Demand.Rounding
open Finset Optimization

variable {n m N t : ℕ} {P : Site n m} (x : Vector P) (C D : Deleted P)
  (R : ℚ)

def points : Finset ℚ :=
  insert R (insert (2*R)
    (((univ ×ˢ C).image fun p => low x p.1 p.2) ∪
     ((univ ×ˢ C).image fun p => high x p.1 p.2)))

def candidates : Finset ℚ :=
  let S := points x C R
  (S ∪ (S ×ˢ S).image (fun p => (p.1+p.2)/2)).filter fun r => R ≤ r ∧ r ≤ 2*R

def bill (t : ℕ) (r : ℚ) :=
  (∑ e ∈ Metric.live P D, (edge x e).charge C r) +
    (t:ℚ) * (∑ i ∈ Dᶜ, (site x i).charge C r)

def cheapest (S : Finset ℚ) (f : ℚ → ℚ) :=
  if h : S.Nonempty then
    (S.filter fun r => f r = S.inf' h f).min' (by
      obtain ⟨i,hi,hf⟩ := exists_mem_eq_inf' h f
      exact ⟨i,mem_filter.mpr ⟨hi,hf.symm⟩⟩)
  else 0

theorem cheapest_spec (S : Finset ℚ) (f : ℚ → ℚ) (hs : S.Nonempty) :
    cheapest S f ∈ S ∧ ∀ j ∈ S, f (cheapest S f) ≤ f j := by
  rw [cheapest,dite_eq_left hs]
  have hm := min'_mem (S.filter fun r => f r = S.inf' hs f) (by
    obtain ⟨i,hi,hf⟩ := exists_mem_eq_inf' hs f
    exact ⟨i,mem_filter.mpr ⟨hi,hf.symm⟩⟩)
  exact ⟨(mem_filter.mp hm).1, fun _ hj => (mem_filter.mp hm).2.le.trans (inf'_le f hj)⟩

def radius (t : ℕ) := cheapest (candidates x C R) (bill x C D t)

theorem points_eq :
    (points x C R).image (fun r : ℚ => (r:ℝ)) = (vectorMetric P x).points C R := by
  simp [points,Metric.points,image_union,image_image,Function.comp_def,low_eq,high_eq]

theorem candidates_eq :
    (candidates x C R).image (fun r : ℚ => (r:ℝ)) = (vectorMetric P x).candidates C R := by
  let S := points x C R
  have he : (S ∪ (S ×ˢ S).image (fun p => (p.1+p.2)/2)).image (fun r : ℚ => (r:ℝ)) =
      representatives ((vectorMetric P x).points C R) := by
    rw [representatives,← points_eq,← prodMap_image_product,image_union,image_image,image_image]
    simp [Function.comp_def,S]
  unfold Metric.candidates
  rw [← he]
  ext u
  simp only [candidates,mem_image,mem_filter,S]
  constructor
  · rintro ⟨r,⟨hr,h₁,h₂⟩,rfl⟩
    exact ⟨⟨_,hr,rfl⟩,by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  rintro ⟨⟨r,hr,rfl⟩,h₁,h₂⟩
  exact ⟨r,⟨hr,by exact_mod_cast h₁,by exact_mod_cast h₂⟩,rfl⟩

theorem candidates_count (hc : C.card ≤ 2*N) :
    let k := 2+4*(P.rank+1)*N
    (candidates x C R).card ≤ k + k*k := by
  have h := (vectorMetric P x).candidates_size C (R:ℝ) hc
  rw [← candidates_eq,card_image_of_injective _ Rat.cast_injective] at h
  exact h

theorem bill_eq (t : ℕ) (r : ℚ) :
    (bill x C D t r : ℝ) = (vectorMetric P x).bill C D t r := by
  simp [bill,Metric.bill,QWindow.charge_eq,edge_eq,site_eq]

theorem radius_spec (hN : 0 < N) (hc : C.card ≤ 2*N)
    (hf : (vectorMetric P x).Feasible D) (hR : 0 < (R:ℝ))
    (hl : (vectorMetric P x).cost D t < factor t N) :
    let r := radius x C D R t
    r ∈ candidates x C R ∧ (r:ℝ) ∈ Set.Icc (R:ℝ) (2*R) ∧
      (vectorMetric P x).bill C D t r < H (2*N) * factor t N / R := by
  obtain ⟨v,hv,_,_,hb⟩ := hf.grid_radius hR hN hc hl
  rw [← candidates_eq] at hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨hr,hmin⟩ := cheapest_spec _ (bill x C D t) ⟨_,hu⟩
  have he := (Rat.cast_le (K := ℝ)).mpr (hmin _ hu)
  rw [bill_eq,bill_eq] at he
  have hh := (mem_filter.mp hr).2
  exact ⟨hr,⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩,he.trans_lt hb⟩

def chargeCost (d : ℕ) := 1+d*(2+(d+1)+1+1)

def billCost (d e t : ℕ) :=
  (1+e*(chargeCost d+1)) + (t+1 + (1+d*(chargeCost d+1)) + 1) + 1

theorem bill_work (t : ℕ) (r : ℚ) :
    Work (fun _ => False) (billCost (P.rank+1) P.ne t) (bill x C D t r) := by
  have ha : (Metric.live P D).card ≤ P.ne := by simpa using card_le_univ (Metric.live P D)
  have hb : Dᶜ.card ≤ P.rank+1 := by simpa using card_le_univ Dᶜ
  unfold bill billCost
  apply Work.add
  · exact (Work.sum _ _ (fun e _ => (edge x e).charge_work C r)).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)
  apply (Work.nat _).mul
  exact (Work.sum _ _ (fun i _ => (site x i).charge_work C r)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)

end ThinTrees.Site.Demand.Rounding
