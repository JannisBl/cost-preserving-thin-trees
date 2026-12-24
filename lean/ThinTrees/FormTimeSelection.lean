module

public import ThinTrees.FormTimeGroups

@[expose] public section

/-! # Rational choices of the group and the cyclic shift

Once the top and bottom lists have been formed, only the distances of
the centers enter the median and shift comparisons. A group is scored
by its cardinality times the square of its radius. Maximizing this score
gives exactly the maximizing groups of the real-valued argument.
-/

namespace ThinTrees.Form.Prices
open Finset Optimization Marked.Instance BinScan
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P}
  {I F : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
  {M : Marked.Instance I F (Vertex n)}

def radiusQ (R : Data P) (b : ℕ) (u : I → Vertex n) (B : Finset I) (i : I) :=
  median (distCost n t b) B (fun j => distQ R (u i) (u j))

def same (S : Finset I) (r : I → ℚ) (i : I) := S.filter fun j => r j = r i

def score (S : Finset I) (r : I → ℚ) (i : I) := ((same S r i).card:ℚ) * (r i)^2

def best (S : Finset I) (r : I → ℚ) :=
  S.filter fun i => ∀ j ∈ S, score S r j ≤ score S r i

theorem best_nonempty (S : Finset I) (r : I → ℚ) (h : S.Nonempty) :
    (best S r).Nonempty := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (score S r) h
  exact ⟨i,mem_filter.mpr ⟨hi,hm⟩⟩

variable (h : Represents R Q b) (hM : M.d = d Q) (H : Groups M) (f : F)

include h hM in
theorem Represents.radius {i : I} (hi : i ∈ H.top f) :
    (radiusQ R b M.x (H.bot f) i : ℝ) = H.R i := by
  have hh := H.median f i hi
  simp only [hM,← h.distance] at hh
  exact (recover hh (fun j => (h.dist_work _ _).bits)).1

include h hM in
theorem Represents.same {i : I} (hi : i ∈ H.big f) :
    same (H.big f) (radiusQ R b M.x (H.bot f)) i = H.group f (H.R i) := by
  apply filter_congr
  intro j hj
  rw [← h.radius hM H f (mem_filter.mp hi).1,← h.radius hM H f (mem_filter.mp hj).1]
  norm_cast

include h hM in
theorem Represents.squared {i : I} (hi : i ∈ H.big f) :
    (score (H.big f) (radiusQ R b M.x (H.bot f)) i:ℝ) = H.size f (H.R i)^2 := by
  rw [score,h.same hM H f hi,Groups.size,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rw [h.radius hM H f (mem_filter.mp hi).1]

include h hM in
theorem Represents.best (hg : M.Geometry) {i : I} :
    i ∈ best (H.big f) (radiusQ R b M.x (H.bot f)) ↔
      i ∈ H.big f ∧ H.size f (H.R i) = H.budget f := by
  rw [Prices.best,mem_filter]
  apply and_congr_right
  intro hi
  have hr : H.R i ∈ H.radii f := mem_image_of_mem _ hi
  have hn : (H.radii f).Nonempty := ⟨_,hr⟩
  have hs (j : I) (hj : j ∈ H.big f) : 0 ≤ H.size f (H.R j) :=
    mul_nonneg (Real.sqrt_nonneg _) (H.R_pos hg hj).le
  have hc (j : I) (hj : j ∈ H.big f) :
      score (H.big f) (radiusQ R b M.x (H.bot f)) j ≤
        score (H.big f) (radiusQ R b M.x (H.bot f)) i ↔ H.size f (H.R j) ≤ H.size f (H.R i) := by
    rw [← sq_le_sq₀ (hs j hj) (hs i hi),← h.squared hM H f hj,← h.squared hM H f hi]
    norm_cast
  constructor
  · intro hw
    apply le_antisymm (H.size_le hr)
    rw [Groups.budget,dite_eq_left hn]
    apply sup'_le
    intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact (hc _ hj).mp (hw _ hj)
  intro he j hj
  exact (hc _ hj).mpr (he ▸ H.size_le (mem_image_of_mem _ hj))

def termQ (R : Data P) (u v : I → Vertex n) (i j : I) :=
  distQ R (u i) (u j) - distQ R (u i) (v i) - distQ R (u j) (v j)

omit [Fintype I] [DecidableEq I] [DecidableEq F] in
include h hM in
theorem Represents.term (i j : I) : (termQ R M.x M.y i j : ℝ) = M.term M.d i j := by
  simp [termQ,Marked.Instance.term,hM,h.distance]

include h hM in
omit [Fintype I] [DecidableEq F] in
theorem Represents.shift (S B : Finset I) (g : I → I) :
    BestShift S B (M.term M.d) g ↔
      ∃ hn : NeZero B.card, letI := hn
        ∃ (enum : Fin B.card ≃ ↥B) (pos : ↥S ↪ Fin B.card) (k : Fin B.card),
          let shift := fun (l : Fin B.card) (i : I) =>
            if hi : i ∈ S then (enum (pos ⟨i, hi⟩ + l)).val else i
          g = shift k ∧ ∀ l, ∑ i ∈ S, termQ R M.x M.y i (shift l i) ≤
            ∑ i ∈ S, termQ R M.x M.y i (g i) := by
  have hh (a c : I → I) :
      (∑ i ∈ S, M.term M.d i (a i)) ≤ ∑ i ∈ S, M.term M.d i (c i) ↔
      (∑ i ∈ S, termQ R M.x M.y i (a i)) ≤ ∑ i ∈ S, termQ R M.x M.y i (c i) := by
    rw [← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_sum,h.term hM]
  simp only [BestShift,hh]

def scoreCost (N D : ℕ) := (N+1)+(2+2*((5+4*D)+1))+1
def shiftCost (N D : ℕ) := 1+N*(((D+D+1)+D+1)+1)

omit [DecidableEq I] in
theorem score_work (R : Data P) (b : ℕ) (u : I → Vertex n) (S B : Finset I) (i : I) :
    Work (input R) (scoreCost (Fintype.card I) (distCost n t b))
      (score S (radiusQ R b u B) i) := by
  have hs := card_le_univ (same S (radiusQ R b u B) i)
  exact ((Work.nat _).mul (median_work.pow 2)).mono (by unfold scoreCost; omega)

omit [DecidableEq I] in
include h in
theorem Represents.shift_work (u v : I → Vertex n) (S : Finset I) (g : I → I) :
    Work (input R) (shiftCost (Fintype.card I) (distCost n t b))
      (∑ i ∈ S, termQ R u v i (g i)) := by
  have he (i : I) := ((h.dist_work (u i) (u (g i))).sub
      (h.dist_work (u i) (v i))).sub (h.dist_work (u (g i)) (v (g i)))
  refine (Work.sum S _ (fun i _ => he i)).mono ?_
  unfold shiftCost
  gcongr
  exact card_le_univ _

end ThinTrees.Form.Prices
