module

public import ThinTrees.Statement

@[expose] public section
/-!
# A covering tour from cut connectivity

Start with one vertex. Each excursion along a previously unused edge visits
its other endpoint and returns, so each cut pays at most twice per used
edge. A maximal set of used edges then gives a list covering all vertices.
-/

open scoped BigOperators

namespace ThinTrees

/-- Number of adjacent pairs in the list on different sides of the cut. -/
def changes {α : Type} (s : α → Bool) : (w : List α) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if s a ≠ s b then 1 else 0) + changes s (b :: t)

private theorem changes_join {n : ℕ} (s : Fin n → Bool) (p : List (Fin n))
    (a : Fin n) (q : List (Fin n)) :
    changes s (p ++ a :: q) = changes s (p ++ [a]) + changes s (a :: q) := by
  induction p with
  | nil => simp [changes]
  | cons u p ih =>
    cases p with
    | nil => simp [changes]
    | cons v p =>
      simp only [List.cons_append, changes] at ih ⊢
      omega

private theorem changes_excursion {n : ℕ} (s : Fin n → Bool) (p : List (Fin n))
    (a b : Fin n) (q : List (Fin n)) :
    changes s (p ++ a :: b :: a :: q) =
      changes s (p ++ a :: q) + (if s a ≠ s b then 2 else 0) := by
  rw [changes_join s p a (b :: a :: q), changes_join s p a q]
  by_cases h : s a ≠ s b
  · simp only [changes, ite_eq_left h, ite_eq_left (Ne.symm h)]
    omega
  · have heq : s a = s b := not_not.mp h
    simp [changes, heq]

private theorem cut_cost_insert {n m : ℕ} (G : Graph n m) (U : Finset (Fin m))
    (e : Fin m) (he : e ∉ U) (s : Fin n → Bool) :
    (∑ i ∈ G.cut s, incidence (insert e U) i) =
      (∑ i ∈ G.cut s, incidence U i) +
        (if s (G.src e) ≠ s (G.dst e) then 1 else 0) := by
  calc
    _ = ∑ i ∈ G.cut s, (incidence U i + if e = i then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases h : i = e
      · subst i
        simp [incidence, he]
      · simp [incidence, h, Ne.symm h]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [Graph.cut]

/-- Insert a round trip at an occurrence of an endpoint of the new edge. -/
private theorem add_excursion {n m : ℕ} (G : Graph n m) (U : Finset (Fin m))
    (e : Fin m) (he : e ∉ U) (w : List (Fin n))
    (htouch : G.src e ∈ w ∨ G.dst e ∈ w)
    (hpay : ∀ s : Fin n → Bool, (changes s w : ℝ) ≤ 2 * (∑ i ∈ G.cut s, incidence U i)) :
    ∃ w' : List (Fin n), (∀ v ∈ w, v ∈ w') ∧
      (G.src e ∈ w' ∧ G.dst e ∈ w') ∧
      ∀ s : Fin n → Bool, (changes s w' : ℝ) ≤
        2 * (∑ i ∈ G.cut s, incidence (insert e U) i) := by
  obtain ⟨a, b, ha, hab⟩ : ∃ a b : Fin n, a ∈ w ∧
      ((a = G.src e ∧ b = G.dst e) ∨ (a = G.dst e ∧ b = G.src e)) := by
    rcases htouch with h | h
    · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨p, q, hpq⟩ := List.append_of_mem ha
  subst w
  refine ⟨p ++ a :: b :: a :: q, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_append, List.mem_cons] at hv ⊢
    tauto
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro s
    have hiff : s a ≠ s b ↔ s (G.src e) ≠ s (G.dst e) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact ne_comm
    rw [changes_excursion, Nat.cast_add, cut_cost_insert G U e he s]
    by_cases h : s a ≠ s b
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      push_cast
      linarith only [hpay s]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      simpa using hpay s

/-- A connected edge set admits a single vertex list covering every vertex
and crossing each cut at most twice for each edge of the set in that cut. -/
theorem covering_tour {n m : ℕ} (hn : 0 < n) (G : Graph n m) (T : Finset (Fin m))
    (hT : G.Connects T) :
    ∃ w : List (Fin n), (∀ v, v ∈ w) ∧
      ∀ s : Fin n → Bool, (changes s w : ℝ) ≤ 2 * (∑ e ∈ G.cut s, incidence T e) := by
  classical
  let root : Fin n := ⟨0, hn⟩
  let C := Finset.univ.filter fun U : Finset (Fin m) =>
    U ⊆ T ∧ ∃ w : List (Fin n), root ∈ w ∧
      (∀ e ∈ U, G.src e ∈ w ∧ G.dst e ∈ w) ∧
      ∀ s : Fin n → Bool, (changes s w : ℝ) ≤ 2 * (∑ i ∈ G.cut s, incidence U i)
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨Finset.empty_subset _, [root], by simp, ?_, ?_⟩
    · simp
    · intro s
      simp [changes, incidence]
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image C Finset.card hC
  obtain ⟨hUT, w, hroot, hends, hpay⟩ := (Finset.mem_filter.mp hU).2
  refine ⟨w, ?_, ?_⟩
  · intro v
    by_contra hv
    let r : Fin n → Bool := fun u => decide (u ∈ w)
    have hr : NontrivialCut r := ⟨root, v, by simp [r, hroot, hv]⟩
    obtain ⟨e, heT, her⟩ := hT r hr
    have heU : e ∉ U := by
      intro h
      obtain ⟨hs, hd⟩ := hends e h
      exact her (by simp [r, hs, hd])
    have htouch : G.src e ∈ w ∨ G.dst e ∈ w := by
      by_cases hs : G.src e ∈ w
      · exact Or.inl hs
      · right
        by_contra hd
        exact her (by simp [r, hs, hd])
    obtain ⟨w', hsub, he', hpay'⟩ := add_excursion G U e heU w htouch hpay
    have hnew : insert e U ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_subset heT hUT,
        w', hsub root hroot, ?_, hpay'⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hie | hiU
      · subst i
        exact he'
      · obtain ⟨hs, hd⟩ := hends i hiU
        exact ⟨hsub _ hs, hsub _ hd⟩
    have hc := hmax _ hnew
    rw [Finset.card_insert_of_notMem heU] at hc
    omega
  · intro s
    have hmono : (∑ i ∈ G.cut s, incidence U i) ≤ ∑ i ∈ G.cut s, incidence T i := by
      refine Finset.sum_le_sum ?_
      intro i _
      by_cases hi : i ∈ U
      · simp [incidence, hi, hUT hi]
      · by_cases hiT : i ∈ T <;> simp [incidence, hi, hiT]
    exact (hpay s).trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

end ThinTrees
