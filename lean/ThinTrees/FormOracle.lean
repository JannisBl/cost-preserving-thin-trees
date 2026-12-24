module

public import ThinTrees.FormBudget
public import ThinTrees.MarkedPacking

@[expose] public section

/-! # The two matrix responses and their uniform normalization -/

noncomputable section
namespace ThinTrees.Form
open Matrix Finset Filter
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
variable {P : Pool T} {Y : Mat n} {C K : ℝ}

theorem size_pos (T : Pack G x t) (hn : 0 < n) (ht : 0 < t) : 0 < size T := by
  let i : Fin t := ⟨0,ht⟩
  have hu := Frame.tree_card G (T i).property.1
  obtain ⟨e,he⟩ := card_pos.mp (hu.symm ▸ hn : 0 < (T i).val.card)
  refine sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨e,mem_univ _,Nat.cast_pos.mpr ?_⟩
  exact lt_of_lt_of_le (show 0 < mark (T i).val e by simp [mark,he])
    (single_le_sum (f := fun j => mark (T j).val e) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem eps_pos (T : Pack G x t) (hn : 0 < n) (ht : 0 < t) : 0 < eps T := by
  have := size_pos T hn ht
  unfold eps
  positivity

theorem coeff_nn (T : Pack G x t) (hn : 0 < n) (ht : 0 < t) : 0 ≤ coeff T := by
  have := size_pos T hn ht
  have := eps_pos T hn ht
  unfold coeff
  positivity

theorem cap_nn (P : Pool T) (hn : 0 < n) (ht : 0 < t) : 0 ≤ cap P :=
  le_trans (mul_nonneg (by norm_num) (coeff_nn T hn ht)) (le_max_left _ _)

theorem length_eps_le (T : Pack G x t) (hn : 0 < n) (ht : 0 < t)
    (hy : Y.PosSemidef) (h1 : Y.trace = 1) :
    length T (dist Y (eps T)) ≤ 1.01 * (Y * T.lap).trace := by
  have ha := size_pos T hn ht
  have h : size T * eps T = 1/100 * (1/((n:ℝ)+1)^2) := by unfold eps; field_simp
  have hh := (div_le_iff₀' (by positivity : 0 < ((n:ℝ)+1)^2)).mpr (vertex_energy T ht hy h1)
  exact (length_dist_le T Y (eps_pos T hn ht).le).trans (by linarith only [hh,h])

def Triangle (Y : Mat n) (ε : ℝ) :=
  ∀ a b c, dist₀ Y a c ≤ dist₀ Y a b + dist₀ Y b c + ε

/-- All remaining geometric work in the price reduction is independent of
the block response algorithm and of the choice of refinement tests. -/
def Centers (C : ℝ) : Prop :=
  ∀ {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t} (P : Pool T),
    0 < n → 0 < t → ∀ Q : Blocks P, Test Q → Triangle (totalTest Q) (eps T) →
      Nonempty (Classes P (totalTest Q) (eps T) (price (record P) (gamma t) Q) C)

theorem coeff_grid (T : Pack G x t) (d : ℕ) : Clears d (coeff T) := by
  rw [coeff, eps, one_div, div_inv_eq_mul, size_trees]
  refine ⟨(d:ℤ) * ((2*gamma t*(t*n)+1) * (100*(n+1)^2*(t*n))),?_⟩
  push_cast
  rfl

structure Answer (P : Pool T) (Q : Blocks P) (L : Mat n) : Prop where
  grid : OnGrid (denominator (Fintype.card P.Edge)) L
  symm : L.IsHermitian
  cuts : ∀ s, ground s ⬝ᵥ L *ᵥ ground s ≤ 22 * T.load s
  entries : ∀ i j, |L i j| ≤ cap P
  gain : margin n ≤ (totalTest Q * L).trace - (∑ e, price (record P) (gamma t) Q e) +
    allowance t * Hstar P (price (record P) (gamma t) Q)

variable {Q : Blocks P}

theorem triangle_answer (hn : 0 < n) (ht : 0 < t) (hQ : Test Q)
    (htri : ¬ Triangle (totalTest Q) (eps T)) : ∃ L, Answer P Q L := by
  unfold Triangle at htri
  push Not at htri
  obtain ⟨a,b,c,h⟩ := htri
  have hc := coeff_nn T hn ht
  refine ⟨coeff T • tri a c b b,(tri_integral _ _ _ _).smul (coeff_grid T _),
    (tri_symm _ _ _ _).smul (star_trivial _),?_,?_,?_⟩
  · intro s
    have hs : Marked.cut s a c - Marked.cut s a b - Marked.cut s c b ≤ 0 := by
      unfold Marked.cut
      cases s a <;> cases s b <;> cases s c <;> norm_num
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,tri,sub_mulVec,dotProduct_sub,pair_cut]
    exact (mul_nonpos_of_nonneg_of_nonpos hc hs).trans
      (mul_nonneg (by norm_num) (load_nn T s))
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (tri_entry _ _ _ _ _ _) hc).trans
      (by rw [mul_comm]; exact le_max_left _ _)
  · let Y := totalTest Q
    have he : dist₀ Y b c = dist₀ Y c b := by simpa [dist] using dist_symm Y 0 b c
    change dist₀ Y a b + dist₀ Y b c + eps T < dist₀ Y a c at h
    rw [he] at h
    have hb : 2 * (gamma t : ℝ) * size T + 1 ≤ (Y * (coeff T • tri a c b b)).trace := by
      have hs := mul_le_mul_of_nonneg_left
        (show eps T ≤ dist₀ Y a c - dist₀ Y a b - dist₀ Y c b by linarith only [h]) hc
      rw [show coeff T * eps T = _ from div_mul_cancel₀ _ (eps_pos T hn ht).ne'] at hs
      simpa only [tri,Matrix.mul_smul,Matrix.mul_sub,trace_smul,trace_sub,smul_eq_mul,dist₀] using hs
    have hμ : margin n ≤ 1 := by
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [margin,div_le_iff₀ (by positivity)]
      nlinarith
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (allowance t)) (Hstar_nn P (price_nn hQ))
    exact hμ.trans (le_add_of_le_of_nonneg (by linarith only [hb,price_sum_le hQ]) h0)

abbrev Batch (P : Pool T) (Q : Blocks P) (C : ℝ) :=
  Classes P (totalTest Q) (eps T) (price (record P) (gamma t) Q) C

def Rejected (P : Pool T) (C : ℝ) (Q : Blocks P) : Prop :=
  Triangle (totalTest Q) (eps T) ∧ ∃ F : Batch P Q C, ¬ F.Passed

theorem metric_answer (hn : 0 < n) (hQ : Test Q)
    (F : Batch P Q C) (hP : F.Passed) (hs : Small t C K) (hK : 0 ≤ K)
    (hm : MarkedEstimate K) : ∃ L, Answer P Q L := by
  obtain ⟨hy,h1⟩ := test_total hQ
  have he := eps_pos T hn hs.pos
  have h0 : 0 ≤ length T (dist (totalTest Q) (eps T)) := by
    apply length_nn
    intro a b
    exact add_nonneg (dist₀_nn hy a b) (by split <;> simp [he.le])
  obtain ⟨L,hl,hg,hprice⟩ := F.best hP (price_nn hQ) he.le hK hm h0
  refine ⟨T.lap + L,(lap_grid T _).add hl.grid,(T.lap_pos hs.pos).isHermitian.add hl.symm,?_,?_,?_⟩
  · intro s
    rw [add_mulVec,dotProduct_add,T.ground_load]
    linarith only [hl.cuts s]
  · intro i j
    rw [Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (lap_entry T i j) (hl.entries i j)).trans
      (le_max_right _ _))
  · have hh := hs.payoff h0 (length_eps_le T hn hs.pos hy h1) hg (Hstar_nn P (price_nn hQ)) hprice
    rw [Matrix.mul_add,trace_add]
    refine le_trans ?_ hh
    rw [margin,div_le_iff₀ (by positivity)]
    linarith only [vertex_energy T hs.pos hy h1]

/-- Test the classes produced at the current metric. A nonmetric input
takes the separate triangle branch and does not request a split. -/
theorem trial (P : Pool T) (hn : 0 < n) (hs : Small t C K)
    (hk : 0 ≤ K) (hm : MarkedEstimate K) (hc : Centers C) :
    Trial (record P) (gamma t) (allowance t) (margin n) (budget T)
      P.group ground T.load (Rejected P C) := by
  have hcap := cap_nn P hn hs.pos
  intro Q hQ
  have ha : Rejected P C Q ∨ ∃ L, Answer P Q L := by
    by_cases h : Triangle (totalTest Q) (eps T)
    · obtain ⟨F⟩ := hc P hn hs.pos Q hQ h
      by_cases htest : F.Passed
      · exact Or.inr (metric_answer hn hQ F htest hs hk hm)
      · exact Or.inl ⟨h,F,htest⟩
    · exact Or.inr (triangle_answer hn hs.pos hQ h)
  rcases ha with hbad|⟨L,hl⟩
  · exact Or.inl hbad
  right
  obtain ⟨p,hdiscrete,h0,hb,hbudget,hp⟩ :=
    choose_deficit P (price (record P) (gamma t) Q) (Nat.cast_nonneg (allowance t))
  have hrat (e : P.Edge) : Clears 1 (p e) := by
    rcases hdiscrete e with h | h
    · rw [h]; exact Clears.zero 1
    · rw [h]; exact Clears.nat _ _
  refine ⟨L,p,⟨hl.grid,hrat,hl.symm,h0,hbudget,hl.cuts,
    response_norm P (Nat.cast_nonneg _) (Nat.cast_nonneg _) hcap hl.symm h0 hb hl.entries
      (budget_pos T) (budget_bound P hn hs.pos)⟩,?_⟩
  exact hp.symm ▸ hl.gain

theorem responsive (hP : P.Tested) (hn : 0 < n) (hs : Small t C K)
    (hk : 0 ≤ K) (hm : MarkedEstimate K) (hc : Centers C) : P.Responsive := by
  refine ⟨margin n,budget T,by unfold margin; positivity,
    budget_pos T,fun Q hQ => ?_⟩
  rcases trial P hn hs hk hm hc Q hQ with ⟨_,F,hbad⟩|h
  · exact (hbad (F.pass_of_tested hP)).elim
  · exact h

theorem responsive_eventually (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hm : MarkedEstimate K) (hc : Centers C) :
    ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ} [Nonempty (Fin n)] {G : Graph (n+1) m}
      {x : EdgeVec m} {T : Pack G x t} (P : Pool T), P.Tested → P.Responsive := by
  filter_upwards [eventually_small hC hK] with t hs
  intro n m hn G x T P hP
  exact responsive hP (Fin.pos_iff_nonempty.mpr hn) hs hK hm hc

theorem tested_implies_responsive (hC : 0 ≤ C) (hc : Centers C) :
    ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ} [Nonempty (Fin n)] {G : Graph (n+1) m}
      {x : EdgeVec m} {T : Pack G x t} (P : Pool T), P.Tested → P.Responsive := by
  obtain ⟨K,hK,hm⟩ := Marked.Instance.marked 100 (by norm_num)
  exact responsive_eventually hK hC hm hc

end ThinTrees.Form
