module

public import ThinTrees.Greedy

@[expose] public section
/-! # Uniform search without knowing the constant in the spanner theorem -/

namespace ThinTrees

/-- Scan a bounded sequence of tests from left to right and stop at
the first success. The starting offset counts completed trials. -/
def firstHit (test : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | k, j+1 => if test k then some k else firstHit test (k+1) j

theorem firstHit_spec (test : ℕ → Bool) (k j : ℕ) :
    match firstHit test k j with
    | none => ∀ i, k ≤ i → i < k+j → test i = false
    | some i => k ≤ i ∧ i < k+j ∧ test i = true ∧ ∀ a, k ≤ a → a < i → test a = false := by
  induction j generalizing k with
  | zero => simp [firstHit]; omega
  | succ j ih =>
    rw [firstHit]
    by_cases h : test k = true
    · simp [h]; omega
    have h' : test k = false := by simpa using h
    rw [ite_eq_right h]
    have hh := ih (k+1)
    cases he : firstHit test (k+1) j <;> rw [he] at hh <;> dsimp only at hh ⊢
    · intro i hi hj
      rcases hi.eq_or_lt with rfl|hlt
      · exact h'
      exact hh i (by omega) (by omega)
    · obtain ⟨hl,hu,ht,hf⟩ := hh
      refine ⟨by omega,by omega,ht,fun i hi hj => ?_⟩
      rcases hi.eq_or_lt with rfl|hlt
      · exact h'
      exact hf i (by omega) hj

theorem doubling (m L : ℕ) (hL : 1 ≤ L) (test : ℕ → Bool)
    (adequate : ∀ i, L ≤ 2^i → test i = true) :
    match firstHit test 0 (Nat.clog 2 m + 1) with
    | none => m < L
    | some i => i ≤ Nat.clog 2 m ∧ 2^i ≤ 2*L ∧ test i = true := by
  have h := firstHit_spec test 0 (Nat.clog 2 m + 1)
  cases he : firstHit test 0 (Nat.clog 2 m + 1) <;> rw [he] at h <;> dsimp only at *
  · by_contra! hn
    have ht := adequate _ (hn.trans (Nat.le_pow_clog (by decide : 1 < 2) m))
    rw [h _ (by omega) (by omega)] at ht
    contradiction
  · rename_i i
    obtain ⟨_,hu,ht,hf⟩ := h
    refine ⟨by omega,?_,ht⟩
    cases i with
    | zero => simp; omega
    | succ i =>
      have hh : 2^i < L := by
        by_contra! hn
        have h' := adequate i hn
        rw [hf i (by omega) (by omega)] at h'
        contradiction
      rw [pow_succ]
      omega

end ThinTrees
