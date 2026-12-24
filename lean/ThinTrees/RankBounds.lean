module

public import ThinTrees.Moves
public import ThinTrees.Grid

@[expose] public section
/-! Convex hulls at the input and the rank inequalities used during
halving. Only necessity at the input and sufficiency on the unit grid
are required. No polyhedral description theorem is assumed. -/

noncomputable section
namespace ThinTrees

variable {m : ℕ} {B : Set (Finset (Fin m))} {y : EdgeVec m}

def RankBounds (B : Set (Finset (Fin m))) (y : EdgeVec m) : Prop :=
  ∀ S : Finset (Fin m), (∑ i ∈ S, y i) ≤ (baseRank B S : ℝ)

theorem cast_mark (A : Finset (Fin m)) (e : Fin m) :
    (mark A e : ℝ) = incidence A e := by
  by_cases h : e ∈ A <;> simp [mark, incidence, h]

theorem incidence_sum (A S : Finset (Fin m)) :
    (∑ i ∈ S, incidence A i) = ((A ∩ S).card : ℝ) := by
  rw [← sum_mark, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (cast_mark A i).symm

theorem rank_of_independencePoly (hy : y ∈ independencePoly B) : RankBounds B y := by
  intro S
  let H := {z : EdgeVec m | (∑ i ∈ S, z i) ≤ (baseRank B S : ℝ)}
  have hsub : incidence '' independentSets B ⊆ H := by
    rintro _ ⟨I, ⟨T, hT, hi⟩, rfl⟩
    change (∑ i ∈ S, incidence I i) ≤ (baseRank B S : ℝ)
    rw [incidence_sum]
    have hle : I ∩ S ⊆ T ∩ S := by
      intro e he
      obtain ⟨hI, hS⟩ := Finset.mem_inter.mp he
      exact Finset.mem_inter.mpr ⟨hi hI, hS⟩
    exact_mod_cast (Finset.card_le_card hle).trans (baseRank_le hT S)
  have hconv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    change (∑ i ∈ S, u i) ≤ (baseRank B S : ℝ) at hu
    change (∑ i ∈ S, v i) ≤ (baseRank B S : ℝ) at hv
    change (∑ i ∈ S, (a * u i + b * v i)) ≤ (baseRank B S : ℝ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans ?_
    rw [← add_mul, hab, one_mul]
  exact convexHull_min hsub hconv hy

/-- The integral rank constraints force each entry to be zero or one.
The rank of the support then certifies an extension to a basis. -/
theorem independent_of_unit_grid (hB : B.Nonempty) (hy : RankBounds B y)
    (hg : OnGrid 1 y) : ∃ I ∈ independentSets B, incidence I = y := by
  classical
  have binary (e : Fin m) : y e = 0 ∨ y e = 1 := by
    obtain ⟨a, ha⟩ := hg e
    have hae : y e = (a : ℝ) := by simpa using ha
    have hle : (a : ℝ) ≤ (baseRank B {e} : ℝ) := by
      simpa only [Finset.sum_singleton, hae] using hy {e}
    have ha' : a ≤ baseRank B {e} := by exact_mod_cast hle
    obtain ⟨T, _, hmax⟩ := baseRank_attained hB {e}
    have hcard : (T ∩ {e}).card ≤ 1 := by
      simpa using Finset.card_le_card (show T ∩ {e} ⊆ ({e} : Finset (Fin m)) from
        fun _ h => (Finset.mem_inter.mp h).2)
    have : a = 0 ∨ a = 1 := by omega
    rcases this with h | h
    · left; simpa [h] using hae
    · right; simpa [h] using hae
  let I := Finset.univ.filter fun e => y e = 1
  have hi : incidence I = y := by
    funext e
    rcases binary e with h | h <;> simp [incidence, I, h]
  obtain ⟨T, hT, hmax⟩ := baseRank_attained hB I
  have hcard : I.card ≤ (T ∩ I).card := by
    have h := hy I
    rw [← hi, incidence_sum, Finset.inter_self, ← hmax] at h
    exact_mod_cast h
  have heq : T ∩ I = I :=
    Finset.eq_of_subset_of_card_le (fun _ h => (Finset.mem_inter.mp h).2) hcard
  refine ⟨I, ⟨T, hT, ?_⟩, hi⟩
  intro i h
  have hh : i ∈ T ∩ I := by rw [heq]; exact h
  exact (Finset.mem_inter.mp hh).1

theorem rank_iff_fits {k : ℕ} (hk : 0 < k) {v : Fin m → ℕ}
    (h : ∀ e, (k : ℝ) * y e = (v e : ℝ)) :
    RankBounds B y ↔ fits B k v := by
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs (S : Finset (Fin m)) : (k : ℝ) * (∑ e ∈ S, y e) = ((∑ e ∈ S, v e : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => h i
  constructor
  · intro hy S
    have hle := mul_le_mul_of_nonneg_left (hy S) hpos.le
    rw [hs] at hle
    exact_mod_cast hle
  · intro hv S
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [hs]
    exact_mod_cast hv S

end ThinTrees
