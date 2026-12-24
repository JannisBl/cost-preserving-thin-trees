module

public import ThinTrees.ExecAdaptiveProof

@[expose] public section

/-! # Supplying moves for the matroid application of deterministic halving

The independence oracle is used only to specify a permissible next move.
The answers of the sign algorithm give a path of the unrestricted
adaptive procedure. Its prize and cut estimates therefore apply to the
same output that preserves fractional independence. -/

namespace ThinTrees.ExecAdaptive
open ThinTrees.Runtime Runtime.ExecPrize Marginal PrizeAlgorithm MoveSearch

variable {m k q : ℕ} {B : Set (Subsets m)} {U R : Subsets m} {a : Fin m → ℕ}
    {oracle : Subsets m → Bool} {minimize : MinPlan m}

private theorem complete (hv : fits B (2*k) (counts a R ∅)) : afterRounding B k a R := by
  intro S
  have hs := hv S
  simp only [counts, mark, Finset.notMem_empty, ↓reduceIte, add_zero,
    ← Finset.mul_sum, Nat.mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_left hs (by decide : 0 < 2)

theorem supplied_path (h : MoveSearch.Correct B oracle) (hb : B.Nonempty) (hex : HasExchange B)
    (hm : Minimizes minimize q (2*k*m)) (est : Estimate m)
    (N : ℕ) (hd : Disjoint U R) (hv : fits B (2*k) (counts a R U)) (hn : U.card ≤ N) :
    let p := sign minimize k a est N U R
    let T := p.run oracle
    (∃ L, Path est U R L T) ∧ afterRounding B k a T ∧
      p.cost oracle ≤ N * (U.card^2 * (2*((q+1)*m))) := by
  induction N generalizing U R with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst U
    exact ⟨⟨[],.done⟩,complete hv,Nat.zero_le _⟩
  | succ N ih =>
    rcases U.eq_empty_or_nonempty with rfl | ho
    · simp only [sign,↓reduceIte,Plan.run,Plan.cost]
      exact ⟨⟨[],.done⟩,complete hv,Nat.zero_le _⟩
    obtain ⟨⟨t,ht,hl⟩,hcost⟩ := find_move h hb hex hm hd hv ho
    obtain ⟨hdl,hdr⟩ := valid_states hd t
    have hd' := decrease hl.1
    have hstep : Disjoint (rest U t) (selected est U R t) ∧
        fits B (2*k) (counts a (selected est U R t) (rest U t)) := by
      unfold selected
      dsimp only
      split
      · exact ⟨hdl,hl.2.2.1⟩
      exact ⟨hdr,hl.2.2.2⟩
    obtain ⟨⟨L,hL⟩,hok,hcount⟩ := ih hstep.1 hstep.2 (by omega)
    simp only [sign,ho.ne_empty,↓reduceIte,Plan.run_bind,Plan.cost_bind,ht]
    refine ⟨⟨t::L,.next hl.1 hl.2.1 hL⟩,hok,?_⟩
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add (hcount.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd'.le _)))) hcost

theorem supplied (M : DenseLP.Machine) (ls : LightSpanner) :
    ∃ Λ₀, 1 ≤ Λ₀ ∧ ∀ m, ∃ A : Half m Λ₀,
      A.queries = (libraryOracles m).queries ∧ A.run = plan M ExecTemplate.build := by
  obtain ⟨Λ₀,h₀,halg⟩ := correct M ls.input
  refine ⟨Λ₀,h₀,fun m => ⟨⟨(libraryOracles m).queries,plan M ExecTemplate.build,?_⟩,rfl,rfl⟩⟩
  intro b k a O l p ε B oracle h hb hex hΛ _ hO hf hl hp hpo he hu
  have hi : Inputs b O l p ε := ⟨hΛ,hO,hl,hpo,he,hu⟩
  let o := libraryOracles m
  obtain ⟨⟨L,hL⟩,hok,hcount⟩ := supplied_path h hb hex (o.rank_min k)
    (estimator M hi) O.card (by simp) hf le_rfl
  obtain ⟨hsub,J,hJ,hjeq,hpr,hcuts⟩ := halg hi hp hL
  subst J
  rw [show O.card * (O.card^2 * (2*((o.queries k+1)*m))) =
    2*O.card^3*(o.queries k+1)*m by ring] at hcount
  simp only [plan,dite_eq_left hi,Parameters.plan,Plan.run_bind,Plan.run,
    Plan.cost_bind,Plan.cost,add_zero]
  exact ⟨hcount,_,hsub,hok,hJ,hpr,hcuts⟩

end ThinTrees.ExecAdaptive
