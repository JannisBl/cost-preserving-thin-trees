module

public import ThinTrees.DemandLP

@[expose] public section

/-! # Ordering terminal distances and touch thresholds -/

noncomputable section
namespace ThinTrees.Site.Demand
open Finset

def H (n : ℕ) : ℝ := harmonic n

lemma H_pos {n : ℕ} (hn : 0 < n) : 0 < H n := by
  unfold H
  exact_mod_cast harmonic_pos hn.ne'

lemma H_succ (n : ℕ) : H (n+1) = H n + 1 / ((n+1:ℕ):ℝ) := by
  simp [H,harmonic_succ]

lemma H_mono : Monotone H := monotone_nat_of_le_succ fun i ↦ by rw [H_succ]; simp; positivity

variable {α : Type}

def index (S : Finset α) (f : α → ℝ) (a : α) :=
  (S.filter fun b ↦ f b ≤ f a).card

lemma index_pos {S : Finset α} (f : α → ℝ) {a} (ha : a ∈ S) :
    0 < index S f a := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,le_rfl⟩⟩

lemma index_sum (S : Finset α) (f : α → ℝ) :
    ∑ a ∈ S, 1 / (index S f a:ℝ) ≤ H S.card := by
  classical
  induction S using strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs,H]
    obtain ⟨a,ha,hmax⟩ := exists_max_image S f hs
    have hi : index S f a = S.card := by
      unfold index
      rw [filter_true_of_mem hmax]
    have hle : ∑ b ∈ S.erase a, 1 / (index S f b:ℝ) ≤ H (S.erase a).card := by
      refine le_trans (sum_le_sum ?_) (ih (S.erase a) (erase_ssubset ha))
      intro b hb
      apply one_div_le_one_div_of_le
      · exact_mod_cast index_pos f hb
      exact_mod_cast card_le_card (filter_subset_filter _ (erase_subset a S))
    have he : (S.erase a).card + 1 = S.card := card_erase_add_one ha
    rw [← sum_erase_add _ _ ha,hi,← he,H_succ]
    exact add_le_add hle le_rfl

variable {n m t N : ℕ} {P : Site n m} {M : Demand P N} {A : Tails P t}
  {D : Finset (Fin (P.rank+1))} {L : Metric P}

def distance (L : Metric P) (M : Demand P N) (A : Tails P t)
    (D : Finset (Fin (P.rank+1))) (i : Fin N) :=
  L.d (M.term A D i true) (M.term A D i false)

theorem long_demands (hN : 0 < N) (hn : L.length D M A = 1) :
    ∃ (R : ℝ) (S : Finset (Fin N)), 0 < R ∧ S.Nonempty ∧
      (∀ i ∈ S, 8 * R ≤ distance L M A D i) ∧
      1 ≤ 8 * H N * (S.card:ℝ) * R := by
  let f := distance L M A D
  let g := fun i ↦ - f i
  have hp := H_pos hN
  have hn' : ∑ i, f i = 1 := hn
  have hs : ∑ i, 1 / (index univ g i:ℝ) ≤ ∑ i, H N * f i := by
    rw [← mul_sum,hn',mul_one]
    simpa using index_sum univ g
  have hu : (univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,mem_univ _⟩
  obtain ⟨i,hi,hle⟩ := exists_le_of_sum_le hu hs
  have hp' : (0:ℝ) < index univ g i := by exact_mod_cast index_pos g hi
  have hf : 0 < f i := pos_of_mul_pos_right ((by positivity : 0 < 1/(index univ g i:ℝ)).trans_le hle) hp.le
  refine ⟨f i / 8,univ.filter (fun j ↦ g j ≤ g i),by positivity,
    ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩,?_,?_⟩
  · intro j hj
    change 8 * (f i / 8) ≤ f j
    have : -f j ≤ -f i := (mem_filter.mp hj).2
    linarith
  change 1 ≤ 8 * H N * (index univ g i:ℝ) * (f i / 8)
  linarith only [(div_le_iff₀ hp').mp hle]

end ThinTrees.Site.Demand
