module

public import ThinTrees.OddBlock
public import ThinTrees.Rank

@[expose] public section
/-!
# Sign choices that preserve all rank bounds

The state consists of the free odd entries O and the entries R already
rounded up. Both children of a move must admit a continuation. A proof of
Moves therefore supplies a legal move even when a later sign choice depends
on the previous ones.
-/

namespace ThinTrees

variable {m : ℕ}

inductive Moves (ok : Finset (Fin m) → Prop) :
    Finset (Fin m) → Finset (Fin m) → Prop where
  | done {R : Finset (Fin m)} : ok R → Moves ok ∅ R
  | single {O R : Finset (Fin m)} {e : Fin m} : e ∈ O →
      Moves ok (O.erase e) R →
      Moves ok (O.erase e) (insert e R) →
      Moves ok O R
  | pair {O R : Finset (Fin m)} {e f : Fin m} : e ∈ O → f ∈ O → e ≠ f →
      Moves ok ((O.erase e).erase f) (insert e R) →
      Moves ok ((O.erase e).erase f) (insert f R) →
      Moves ok O R

def mark (A : Finset (Fin m)) (e : Fin m) : ℕ := if e ∈ A then 1 else 0

def counts (a : Fin m → ℕ) (R O : Finset (Fin m)) (e : Fin m) : ℕ :=
  2 * (a e + mark R e) + mark O e

def fits (B : Set (Finset (Fin m))) (k : ℕ) (v : Fin m → ℕ) : Prop :=
  ∀ S, (∑ e ∈ S, v e) ≤ k * baseRank B S

def afterRounding (B : Set (Finset (Fin m))) (k : ℕ) (a : Fin m → ℕ)
    (R : Finset (Fin m)) : Prop :=
  fits B k (fun e => a e + mark R e)

theorem sum_mark (O S : Finset (Fin m)) : ∑ i ∈ S, mark O i = (O ∩ S).card := by
  have hf : S.filter (fun i => i ∈ O) = O ∩ S := by
    ext i
    simp [and_comm]
  unfold mark
  rw [← Finset.sum_filter, hf]
  simp

private theorem mark_sum_single (S : Finset (Fin m)) (e : Fin m) :
    (∑ i ∈ S, if i = e then 1 else 0 : ℕ) = mark S e := by
  by_cases h : e ∈ S <;> simp [mark, h]

private theorem score_down (a : Fin m → ℕ) (R O S : Finset (Fin m))
    {e : Fin m} (he : e ∈ O) :
    (∑ i ∈ S, counts a R (O.erase e) i) + mark S e = ∑ i ∈ S, counts a R O i := by
  rw [← mark_sum_single, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = e
  · subst i
    simp [counts, mark, he]
  · simp [counts, mark, h]

private theorem score_up (a : Fin m → ℕ) (R O S : Finset (Fin m))
    {e : Fin m} (he : e ∈ O) :
    (∑ i ∈ S, counts a (insert e R) (O.erase e) i) ≤
      (∑ i ∈ S, counts a R O i) + mark S e := by
  rw [← mark_sum_single, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i = e
  · subst i
    by_cases hR : e ∈ R <;> simp [counts, mark, he, hR] <;> omega
  · simp [counts, mark, h]

private theorem tight_closed (B : Set (Finset (Fin m))) (hB : B.Nonempty)
    (hex : HasExchange B) (d : ℕ) (v : Fin m → ℕ) (hv : fits B d v)
    {S T : Finset (Fin m)} (hS : ∑ e ∈ S, v e = d * baseRank B S)
    (hT : ∑ e ∈ T, v e = d * baseRank B T) :
    (∑ e ∈ S ∩ T, v e = d * baseRank B (S ∩ T)) ∧
    (∑ e ∈ S ∪ T, v e = d * baseRank B (S ∪ T)) := by
  have h := Nat.mul_le_mul_left d (baseRank_submod hB hex S T)
  rw [Nat.mul_add, Nat.mul_add] at h
  have hsum : (∑ e ∈ S ∪ T, v e) + (∑ e ∈ S ∩ T, v e) =
      (∑ e ∈ S, v e) + ∑ e ∈ T, v e := Finset.sum_union_inter
  have hi := hv (S ∩ T)
  have hu := hv (S ∪ T)
  omega

private theorem pair_fit {B : Set (Finset (Fin m))} {d : ℕ} {a : Fin m → ℕ}
    {R O : Finset (Fin m)} {e f : Fin m} (he : e ∈ O) (hf : f ∈ O) (hef : e ≠ f)
    (hv : fits B d (counts a R O))
    (ht : ∀ S, (∑ i ∈ S, counts a R O i) = d * baseRank B S → (e ∈ S ↔ f ∈ S)) :
    fits B d (counts a (insert e R) ((O.erase e).erase f)) := by
  intro S
  have h1 := score_up a R O S he
  have h2 := score_down a (insert e R) (O.erase e) S
    (Finset.mem_erase.mpr ⟨Ne.symm hef, hf⟩)
  rcases (hv S).eq_or_lt with h | h
  · have heq : mark S e = mark S f := by simp only [mark, ht S h]
    omega
  · have hle : mark S e ≤ 1 := by unfold mark; split <;> omega
    omega

/-- Every integral vector satisfying the rank inequalities at even
scale admits a full tree of legal sign choices on its odd entries. -/
theorem legal_moves {B : Set (Finset (Fin m))} (hB : B.Nonempty)
    (hex : HasExchange B) (k : ℕ) (a : Fin m → ℕ) (O R : Finset (Fin m))
    (hv : fits B (2 * k) (counts a R O)) : Moves (afterRounding B k a) O R := by
  refine Nat.strong_induction_on
    (motive := fun n => ∀ U : Finset (Fin m), U.card = n → ∀ P,
      fits B (2 * k) (counts a P U) → Moves (afterRounding B k a) U P)
    O.card ?_ O rfl R hv
  intro n ih U hn P h
  rcases U.eq_empty_or_nonempty with h0 | hne
  · subst U
    apply Moves.done
    intro S
    have hS := h S
    simp only [counts, mark, Finset.notMem_empty, ite_false, add_zero,
      ← Finset.mul_sum, Nat.mul_assoc] at hS
    exact Nat.le_of_mul_le_mul_left hS (by decide : 0 < 2)
  let F := {S : Finset (Fin m) | (∑ e ∈ S, counts a P U e) = (2 * k) * baseRank B S}
  have hi : ∀ S ∈ F, ∀ T ∈ F, S ∩ T ∈ F :=
    fun _ hS _ hT => (tight_closed B hB hex _ _ h hS hT).1
  have hu : ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F :=
    fun _ hS _ hT => (tight_closed B hB hex _ _ h hS hT).2
  have hp : ∀ S ∈ F, Even (U ∩ S).card := by
    intro S hS
    change (∑ e ∈ S, counts a P U e) = 2 * k * baseRank B S at hS
    unfold counts at hS
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_mark, Nat.mul_assoc] at hS
    refine ⟨k * baseRank B S - ∑ e ∈ S, (a e + mark P e), ?_⟩
    omega
  have h0 : ∅ ∈ F := by
    obtain ⟨T, _, ht⟩ := baseRank_attained hB ∅
    simp [F, ← ht]
  rcases odd_block F U hne h0 hi hu hp with ⟨e, he, hout⟩ | ⟨e, he, f, hf, hef, ht⟩
  · have hd : (U.erase e).card < n := hn ▸ Finset.card_erase_lt_of_mem he
    refine Moves.single he (ih _ hd _ rfl P ?_) (ih _ hd _ rfl (insert e P) ?_)
    · intro S
      have h1 := score_down a P U S he
      have h2 := h S
      omega
    · intro S
      have h1 := score_up a P U S he
      rcases (h S).eq_or_lt with hS | hS
      · have h0 : mark S e = 0 := ite_eq_right (hout S hS)
        omega
      · have hle : mark S e ≤ 1 := by unfold mark; split <;> omega
        omega
  · have hd : ((U.erase e).erase f).card < n := by
      rw [← hn]
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _))
        (Finset.card_erase_lt_of_mem he)
    refine Moves.pair he hf hef (ih _ hd _ rfl _ (pair_fit he hf hef h ht))
      (ih _ hd _ rfl (insert f P) ?_)
    have hcomm : (U.erase e).erase f = (U.erase f).erase e := by
      ext i
      simp only [Finset.mem_erase]
      tauto
    rw [hcomm]
    exact pair_fit hf he (Ne.symm hef) h (fun S hS => (ht S hS).symm)

end ThinTrees
