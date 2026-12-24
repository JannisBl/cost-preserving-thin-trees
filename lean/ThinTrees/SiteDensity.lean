module

public import ThinTrees.Site

@[expose] public section

/-! # Minimal dense sets and the partition condition -/

noncomputable section
namespace ThinTrees
open Finset

variable {d a k : ℕ} {H : Graph d a} {S : Finset (Fin a)} {Y : Finset (Fin d)} {q : ℝ}

def Graph.StrongOn (H : Graph d a) (S : Finset (Fin a)) (q : ℝ) : Prop :=
  ∀ k (p : Fin d → Fin (k+1)), Function.Surjective p →
    q * k ≤ (((H.crossing p) ∩ S).card : ℝ)

@[simp] theorem Graph.mem_crossing {e : Fin a} {p : Fin d → Fin k} :
    e ∈ H.crossing p ↔ p (H.src e) ≠ p (H.dst e) := mem_filter_univ _

theorem Graph.inside_small (h : ∀ e ∈ S, H.src e ≠ H.dst e) (hy : Y.card ≤ 1) :
    H.inside Y ∩ S = ∅ := by
  ext e
  simp only [mem_inter, mem_inside, notMem_empty, iff_false]
  rintro ⟨⟨ha,hb⟩,he⟩
  exact h e he (card_le_one.mp hy _ ha _ hb)

/-- All nontrivial partitions of a minimal set with density at least q
have at least q times the number of parts minus one crossing edges. -/
theorem Graph.dense_cross (p : Fin d → Fin k) (hp : 2 ≤ (Y.image p).card)
    (hd : q * ((Y.card : ℝ) - 1) ≤ ((H.inside Y ∩ S).card : ℝ))
    (hmin : ∀ Z : Finset (Fin d), Z ⊂ Y → Z.Nonempty →
      ((H.inside Z ∩ S).card : ℝ) ≤ q * ((Z.card : ℝ) - 1)) :
    q * (((Y.image p).card : ℝ) - 1) ≤ (((H.inside Y ∩ S) ∩ H.crossing p).card : ℝ) := by
  let W i := Y.filter fun v ↦ p v = i
  have hm (i) (hi : i ∈ Y.image p) : W i ⊂ Y ∧ (W i).Nonempty := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    refine ⟨⟨filter_subset _ _,fun hr ↦ ?_⟩,⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩⟩
    have hs : Y.image p ⊆ {p v} := by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact mem_singleton.mpr (mem_filter.mp (hr hu)).2
    have := card_le_card hs
    simp at this
    omega
  have hs := sum_le_sum (s := Y.image p) fun i hi ↦ hmin _ (hm i hi).1 (hm i hi).2
  have hv : ∑ i ∈ Y.image p, ((W i).card : ℝ) = Y.card := by
    simpa [W] using sum_fiberwise_of_maps_to (s := Y) (t := Y.image p) (g := p)
      (fun _ h ↦ mem_image_of_mem p h) (fun _ ↦ (1 : ℝ))
  let R := (H.inside Y ∩ S) \ H.crossing p
  have hr : ∑ i ∈ Y.image p, ((H.inside (W i) ∩ S).card : ℝ) = R.card := by
    have he (i) : H.inside (W i) ∩ S = R.filter (fun e ↦ p (H.src e) = i) := by
      ext e
      simp [W,R]
      grind
    have hmap : ∀ e ∈ R, p (H.src e) ∈ Y.image p := fun e he ↦
      mem_image_of_mem p (Graph.mem_inside.mp (mem_inter.mp (mem_sdiff.mp he).1).1).1
    simpa [he] using sum_fiberwise_of_maps_to (s := R) (t := Y.image p) (g := p ∘ H.src)
      hmap (fun _ ↦ (1 : ℝ))
  rw [hr, ← mul_sum, sum_sub_distrib, hv, sum_const, nsmul_eq_mul, mul_one] at hs
  have heq : (R.card : ℝ) + ((H.inside Y ∩ S) ∩ H.crossing p).card =
      (H.inside Y ∩ S).card := by
    exact_mod_cast card_sdiff_add_card_inter
      (H.inside Y ∩ S) (H.crossing p)
  linarith

end ThinTrees
