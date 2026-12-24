module

public import ThinTrees.Tour

@[expose] public section

/-! # From a tour to ordered pairs (§3.1) -/

namespace ThinTrees

variable {α β : Type} {n m : ℕ}

theorem changes_cons_le (s : α → Bool) (a : α) (u : List α) :
    changes s u ≤ changes s (a :: u) := by
  cases u <;> simp [changes]

theorem changes_skip (s : α → Bool) (a b : α) (u : List α) :
    changes s (a :: u) ≤ changes s (a :: b :: u) := by
  cases u with
  | nil => simp [changes]
  | cons c u =>
    simp only [changes]
    split_ifs <;> first | omega | grind

theorem changes_sublist (s : α → Bool) {u v : List α} (h : u.Sublist v) :
    changes s u ≤ changes s v := by
  suffices changes s u ≤ changes s v ∧
      ∀ a, changes s (a :: u) ≤ changes s (a :: v) from this.1
  induction h with
  | slnil => simp
  | @cons u v b h ih =>
    exact ⟨ih.1.trans (changes_cons_le s b v),
      fun a => (ih.2 a).trans (changes_skip s a b v)⟩
  | @cons_cons u v b h ih =>
    refine ⟨ih.2 b, fun a => ?_⟩
    simp only [changes]
    exact Nat.add_le_add_left (ih.2 b) _

theorem changes_map (s : α → Bool) (f : β → α) (w : List β) :
    changes s (w.map f) = changes (s ∘ f) w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u => simp [changes, Function.comp_def] at ih ⊢; omega

private theorem repeat_head (s : α → Bool) (a : α) (k : ℕ) (l : List α) :
    changes s (a :: List.replicate k a ++ l) = changes s (a :: l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, changes, ne_eq, not_true_eq_false,
      ite_false, zero_add] at ih ⊢
    exact ih

/-- Repeating a vertex any number of times, including zero, cannot increase
the number of transitions. This covers ties in the endpoint order. -/
theorem changes_repeat (s : α → Bool) (k : α → ℕ) (w : List α) :
    changes s (w.flatMap fun a => List.replicate (k a) a) ≤ changes s w := by
  let f := fun a => List.replicate (k a) a
  suffices changes s (w.flatMap f) ≤ changes s w ∧
      ∀ b, changes s (b :: w.flatMap f) ≤ changes s (b :: w) from this.1
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons]
    cases h : k a with
    | zero =>
      simp only [f, h, List.replicate_zero, List.nil_append]
      exact ⟨ih.1.trans (changes_cons_le s a u), fun b => (ih.2 b).trans (changes_skip s b a u)⟩
    | succ i =>
      have ha : f a = a :: List.replicate i a := by simp [f,h,List.replicate_succ]
      rw [ha]
      constructor
      · rw [repeat_head]
        exact ih.2 a
      · intro b
        simp only [List.cons_append, changes]
        have hh := repeat_head s a i (u.flatMap f)
        rw [List.cons_append] at hh
        rw [hh]
        exact Nat.add_le_add_left (ih.2 a) _

abbrev Ends (m : ℕ) := Fin m × Bool

def Graph.endpoint (G : Graph n m) (e : Ends m) : Fin n :=
  if e.2 then G.dst e.1 else G.src e.1

def Separated (b : Ends m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun e => b (e, false) ≠ b (e, true))

def ListsPairs (O : Finset (Fin m)) (l : List (Ends m)) : Prop :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ i.1 ∈ O

theorem Graph.separated_cut (G : Graph n m) (s : Fin n → Bool) :
    Separated (s ∘ G.endpoint) = G.cut s := by
  ext
  simp [Separated, Graph.cut, Graph.endpoint]

/-- Expand each visit by the incident endpoint labels, then keep the first
occurrence of each label. For every cut the expansion only repeats bits. -/
theorem Graph.order_endpoints (G : Graph n m) (w : List (Fin n)) (hw : ∀ v, v ∈ w)
    (O : Finset (Fin m)) :
    ∃ l, ListsPairs O l ∧ ∀ s : Fin n → Bool, changes (s ∘ G.endpoint) l ≤ changes s w := by
  classical
  let f := fun v => (Finset.univ.filter fun i : Ends m => i.1 ∈ O ∧ G.endpoint i = v).toList
  let u := w.flatMap f
  let l := u.reverse.dedup.reverse
  have hsub : l.Sublist u := by simpa [l] using u.reverse.dedup_sublist.reverse
  refine ⟨l, ⟨by simp [l, List.nodup_dedup], ?_⟩, ?_⟩
  · intro i
    simp [l, u, f, hw]
  · intro s
    have hm (v : Fin n) : (f v).map G.endpoint = List.replicate (f v).length v := by
      refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      simp [f] at hi
      exact hi.2
    apply (changes_sublist _ hsub).trans
    rw [← changes_map, List.map_flatMap]
    simpa only [Function.comp_def, hm] using changes_repeat s (fun v => (f v).length) w

end ThinTrees
