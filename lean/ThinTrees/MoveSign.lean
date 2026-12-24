module

public import ThinTrees.MoveSearch
public import ThinTrees.Choice

@[expose] public section

/-! # Adaptive signing with an explicit independence-query bound -/

namespace ThinTrees.MoveSearch

variable {m k q : ℕ} {B : Set (Subsets m)} {O U R : Subsets m} {a : Fin m → ℕ}
  {oracle : Subsets m → Bool} {minimize : MinPlan m}

abbrev Estimate (m : ℕ) := Subsets m → Subsets m → ℚ

/-- A tie takes the first child, as in the proof by conditional expectations. -/
def selected (est : Estimate m) (U R : Subsets m) (t : Trial m) :=
  let W := rest U t
  if est W (right R t) ≤ est W (left R t) then left R t else right R t

/-- Search afresh after each decision. The budget N counts decisions,
not levels in an exhaustively generated tree. -/
def sign (minimize : MinPlan m) (k : ℕ) (a : Fin m → ℕ) (est : Estimate m) :
    ℕ → Subsets m → Subsets m → IndependencePlan m (Subsets m)
  | 0, _, R => .done R
  | n+1, U, R =>
    if U = ∅ then .done R else
    (search minimize k a U R).bind fun result =>
      match result with
      | none => .done R
      | some t => sign minimize k a est n (rest U t) (selected est U R t)

variable {V : Score m} {est : Estimate m} {δ : ℝ}
  (ha : Accurate O V (fun U R => (est U R : ℝ)) δ)
  (hV : CanChoose O V)

include ha hV in
theorem selected_spec (hu : U ⊆ O) (hr : R ⊆ O) (hd : Disjoint U R)
    {t : Trial m} (hl : Legal B k a U R t) :
    rest U t ⊆ O ∧ selected est U R t ⊆ O ∧
    Disjoint (rest U t) (selected est U R t) ∧
    fits B (2*k) (counts a (selected est U R t) (rest U t)) ∧
    V U R ≤ V (rest U t) (selected est U R t) + 2*δ := by
  obtain ⟨he,hf,h₁,h₂⟩ := hl
  have hw : rest U t ⊆ O :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hu)
  have hA : left R t ⊆ O := by
    unfold left
    split
    · exact hr
    exact Finset.insert_subset (hu he) hr
  have hB : right R t ⊆ O := Finset.insert_subset (hu hf) hr
  obtain ⟨hdA,hdB⟩ := valid_states hd t
  have hm : 2*V U R ≤ V (rest U t) (left R t) + V (rest U t) (right R t) := by
    by_cases h : t.1 = t.2
    · simpa [rest,left,right,h] using (hV U R hu hr hd).1 t.2 hf
    simpa [rest,left,right,h] using (hV U R hu hr hd).2 t.1 he t.2 hf h
  obtain ⟨la,ua⟩ := abs_le.mp (ha _ _ hw hA hdA)
  obtain ⟨lb,ub⟩ := abs_le.mp (ha _ _ hw hB hdB)
  refine ⟨hw,?_⟩
  unfold selected
  dsimp only
  split <;> rename_i hc
  · have he' := (Rat.cast_le (K := ℝ)).mpr hc
    exact ⟨hA,hdA,h₁, by linarith only [hm,ua,lb,la,he']⟩
  have he' := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge hc)
  exact ⟨hB,hdB,h₂, by linarith only [hm,ub,la,lb,he']⟩

private theorem done_ok (hv : fits B (2*k) (counts a R ∅)) : afterRounding B k a R := by
  intro S
  have hs := hv S
  simp only [counts, mark, Finset.notMem_empty, ↓reduceIte, add_zero,
    ← Finset.mul_sum, Nat.mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_left hs (by decide : 0 < 2)

variable (h : Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
  (hm : Minimizes minimize q (2*k*m)) (hδ : 0 ≤ δ)

include h hb hex hm hδ ha hV

/-- Run only the better branch at each move. The loss budget and the
oracle calls are both for that same path. -/
theorem sign_spec (N : ℕ) (hu : U ⊆ O) (hr : R ⊆ O) (hd : Disjoint U R)
    (hv : fits B (2*k) (counts a R U)) (hn : U.card ≤ N) :
    let p := sign minimize k a est N U R
    let T := p.run oracle
    T ⊆ O ∧ afterRounding B k a T ∧ V U R ≤ V ∅ T + 2*δ*U.card ∧
      p.cost oracle ≤ N * (O.card^2 * (2*((q+1)*m))) := by
  induction N generalizing U R with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst U
    simpa [sign,Plan.run,Plan.cost] using And.intro hr (done_ok hv)
  | succ N ih =>
    rcases U.eq_empty_or_nonempty with rfl | ho
    · simpa [sign,Plan.run,Plan.cost] using And.intro hr (done_ok hv)
    obtain ⟨⟨t,ht,hl⟩,hcost⟩ := find_move h hb hex hm hd hv ho
    obtain ⟨hw,hs,hdis,hfit,hval⟩ := selected_spec ha hV hu hr hd hl
    have hd' := decrease hl.1
    obtain ⟨hsub,hok,hle,hcount⟩ := ih hw hs hdis hfit (by omega)
    simp only [sign, ho.ne_empty, ↓reduceIte, Plan.run_bind, Plan.cost_bind, ht]
    refine ⟨hsub,hok,?_,?_⟩
    · have hc : ((rest U t).card : ℝ) + 1 ≤ U.card := by exact_mod_cast hd'
      linarith only [hval,hle,mul_le_mul_of_nonneg_left hc hδ]
    · rw [Nat.succ_mul, add_comm]
      exact Nat.add_le_add hcount (hcost.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Finset.card_le_card hu) _)))

/-- At one halving level, at most 2 |O|³ (q+1) m independence calls
suffice for choosing moves. The estimates are supplied separately. -/
theorem sign_odd (hv : fits B (2*k) (counts a ∅ O)) :
    let p := sign minimize k a est O.card O ∅
    let T := p.run oracle
    T ⊆ O ∧ afterRounding B k a T ∧ V O ∅ ≤ V ∅ T + 2*δ*O.card ∧
      p.cost oracle ≤ 2*O.card^3*(q+1)*m := by
  have he := sign_spec ha hV h hb hex hm hδ O.card (Finset.Subset.refl _)
    (Finset.empty_subset _) (by simp) hv le_rfl
  rw [show 2*O.card^3*(q+1)*m = O.card * (O.card^2 * (2*((q+1)*m))) by ring]
  exact he

end ThinTrees.MoveSearch
