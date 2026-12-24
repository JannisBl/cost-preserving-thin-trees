module

public import ThinTrees.MoveHalving

@[expose] public section

/-! # Arbitrary adaptively supplied singleton and pair moves

The supplier sees the current state before sending the next pair. Equal
indices denote a singleton move. Only the two indices must be free.
Every such interaction has at most as many moves as free coordinates.
-/

namespace ThinTrees.ExecAdaptive
open MoveSearch

variable {m : ℕ} {est : Estimate m} {O U R S : Subsets m} {L : List (Trial m)}

inductive Path (est : Estimate m) : Subsets m → Subsets m → List (Trial m) → Subsets m → Prop
  | done {R : Subsets m} : Path est ∅ R [] R
  | next {U R S : Subsets m} {t : Trial m} {L : List (Trial m)} : t.1 ∈ U → t.2 ∈ U →
      Path est (rest U t) (selected est U R t) L S → Path est U R (t::L) S

theorem Path.length (h : Path est U R L S) : L.length ≤ U.card := by
  induction h with
  | done => simp
  | @next U R S t L he _ _ ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (decrease (t := t) he))

/-- A supplier with a continuation for either answer always yields a
complete path, with the desired terminal predicate. -/
theorem exists_path (est : Estimate m) {ok : Subsets m → Prop} (moves : Moves ok U R) :
    ∃ L S, Path est U R L S ∧ ok S := by
  induction moves with
  | done h => exact ⟨[],_,.done,h⟩
  | @single U R e he _ _ ih₁ ih₂ =>
    suffices ∃ L S, Path est (rest U (e,e)) (selected est U R (e,e)) L S ∧ ok S by
      obtain ⟨L,S,hp,hs⟩ := this
      exact ⟨(e,e)::L,S,.next he he hp,hs⟩
    unfold selected
    dsimp only
    split
    · simpa [rest,left] using ih₁
    · simpa [rest,right] using ih₂
  | @pair U R e f he hf hef _ _ ih₁ ih₂ =>
    suffices ∃ L S, Path est (rest U (e,f)) (selected est U R (e,f)) L S ∧ ok S by
      obtain ⟨L,S,hp,hs⟩ := this
      exact ⟨(e,f)::L,S,.next he hf hp,hs⟩
    unfold selected
    dsimp only
    split
    · simpa [rest,left,hef] using ih₁
    · simpa [rest,right] using ih₂

/-- The rank postcondition in `selected_spec` is redundant here. Specialize
it to the free matroid at scale two so it holds even for overlapping masks. -/
private theorem noRestriction (R U : Subsets m) :
    fits {Finset.univ} (2*2) (counts (fun _ => 0) R U) := by
  intro A
  have h : A.card ≤ baseRank {Finset.univ} A := by
    simpa using baseRank_le (B := {Finset.univ}) (T := Finset.univ) (by simp) A
  calc
    _ ≤ ∑ _i ∈ A, (2*2:ℕ) := Finset.sum_le_sum fun i _ => by
      unfold counts mark
      split_ifs <;> norm_num
    _ = 2*2*A.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem Path.score {V : Score m} {δ : ℝ} (h : Path est U R L S)
    (ha : Accurate O V (fun U R => (est U R : ℝ)) δ) (hV : CanChoose O V) (hδ : 0 ≤ δ)
    (hu : U ⊆ O) (hr : R ⊆ O) (hd : Disjoint U R) :
    S ⊆ O ∧ V U R ≤ V ∅ S + 2*δ*U.card := by
  induction h with
  | done => exact ⟨hr,by simp⟩
  | @next U R S t L he hf _ ih =>
    have hl : Legal {Finset.univ} 2 (fun _ => 0) U R t :=
      ⟨he,hf,noRestriction _ _,noRestriction _ _⟩
    obtain ⟨hw,hs,hdis,_,hval⟩ := selected_spec ha hV hu hr hd hl
    obtain ⟨hsub,hle⟩ := ih hw hs hdis
    have hc : ((rest U t).card : ℝ) + 1 ≤ U.card := by
      exact_mod_cast decrease (t := t) he
    exact ⟨hsub,by linarith only [hval,hle,mul_le_mul_of_nonneg_left hc hδ]⟩

end ThinTrees.ExecAdaptive
