module

public import specialized_le_solomon.Transfer
public import specialized_le_solomon.Residual
public import specialized_le_solomon.Halo
public import specialized_le_solomon.Packing

@[expose] public section

/-! One-scale payment. A dense edge is paid for by the sparse spanner
oracle. Every other selected edge can be charged in one of the at most
three-tile neighbourhoods of the residual paths. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical

variable {X J E : Type} {P : Space X} {M : ℝ} {b : Band P E}
  {T : Coarse P J b.L M} {r W : Finset J}

theorem Coarse.nb_linked (T : Coarse P J b.L M) {i : J} (hi : i ∈ r) :
    Linked (T.nb r i) T.c := by
  have hc : i ∈ T.nb r i := mem_filter.mpr ⟨hi,Or.inl rfl⟩
  apply linked_of_spread
  intro Q j hj hq step k hk
  have qi : Q i := by
    rcases (mem_filter.mp hj).2 with rfl|ht
    · exact hq
    exact step j hj i hc ht.swap hq
  rcases (mem_filter.mp hk).2 with rfl|ht
  · exact qi
  exact step i hc k hk ht qi

theorem Coarse.nb_symm (T : Coarse P J b.L M) {i j : J} (hi : i ∈ r) (hj : j ∈ T.nb r i) :
    i ∈ T.nb r j :=
  mem_filter.mpr ⟨hi,((mem_filter.mp hj).2.imp Eq.symm touch.swap)⟩

theorem charge_paths (est : Estimates b T) (hr : r ⊆ T.s)
    (hn : ∀ i ∈ r, T.nb r i ⊆ r ∧ i ∈ T.nb r i ∧ (T.nb r i).card ≤ 3)
    (hm : ∀ i ∈ r, T.m i ≤ 129*b.L) :
    (∑ i ∈ r, b.cost (cells (T.nb r i) T.c)) ≤
      1548 * (b.L/b.μ)^2 * (9*M) := by
  let N := T.nb r
  let a (i) := ∑ j ∈ N i, T.m j
  have hL := b.positive
  have sub : ∀ i ∈ r, N i ⊆ T.s := fun i hi => (hn i hi).1.trans hr
  have ha (i) (hi : i ∈ r) : a i ≤ 387*b.L := by
    have h' : ((N i).card : ℝ) ≤ 3 := by exact_mod_cast (hn _ hi).2.2
    have hh := sum_le_card_nsmul (N i) T.m (129*b.L) (fun j hj => hm _ ((hn i hi).1 hj))
    rw [nsmul_eq_mul] at hh
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right h' hL.le])
  have loc (i) (hi : i ∈ r) := est.chain (N i) (sub _ hi)
    (T.nb_linked hi) (ha i hi)
  choose! d h0 h1 hs hw using loc
  have hd : (∑ i ∈ r, (a i - d i)) ≤ 9*M := by
    refine charge_neighborhoods r N hn (fun _ hi _ hj => T.nb_symm hi hj)
      (fun i => a i - d i) (fun i hi => sub_nonneg.mpr (h1 i hi)) M ?_
    intro u hu dis
    exact T.pay J u N d (fun i hi => sub i (hu hi)) (fun i hi => ⟨_,(hn i (hu hi)).2.1⟩)
      dis (fun i hi => ⟨h0 _ (hu hi),(h1 _ (hu hi)).trans
        ((ha i (hu hi)).trans (by linarith)),hs _ (hu hi)⟩)
  calc
    _ ≤ ∑ i ∈ r, 1548 * (b.L/b.μ)^2 * (a i - d i) := sum_le_sum hw
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem Band.cost_cover (b : Band P E) (S : Set X) (t : Finset J) (U : J → Set X)
    (hc : ∀ e ∈ b.edges, (b.a e ∈ S ∧ b.b e ∈ S) ∨
      ∃ i ∈ t, b.a e ∈ U i ∧ b.b e ∈ U i) :
    (∑ e ∈ b.edges, b.w e) ≤ b.cost S + ∑ i ∈ t, b.cost (U i) := by
  let f := fun (A : Set X) e => if b.a e ∈ A ∧ b.b e ∈ A then b.w e else 0
  have nn (A) (e) (he : e ∈ b.edges) : 0 ≤ f A e := by
    unfold f
    split
    · exact b.positive.le.trans (b.wt _ he).1
    exact le_rfl
  have eq (A) : b.cost A = ∑ e ∈ b.edges, f A e := by
    unfold cost inside; rw [sum_filter]
  simp_rw [eq]
  rw [sum_comm (s := t),← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  rcases hc _ he with h|⟨i,hi,ha,hb⟩
  · apply le_add_of_le_of_nonneg _ (sum_nonneg (fun j _ => nn _ _ he))
    exact (ite_eq_left h).symm.le
  apply le_add_of_nonneg_of_le (nn _ _ he)
  exact le_trans (show b.w e ≤ f (U i) e from (ite_eq_left (And.intro ha hb)).symm.le)
    (single_le_sum (f := fun j => f (U j) e) (fun j _ => nn _ _ he) hi)

theorem pay_tiles (est : Estimates b T)
    (he : ∀ e ∈ b.edges, b.a e ∈ cells T.s T.c ∧ b.b e ∈ cells T.s T.c) :
    (∑ e ∈ b.edges, b.w e) ≤ 10000000000 * (b.χ * (b.L / b.μ) + (b.L / b.μ)^2) * (M + b.L) := by
  obtain ⟨r,hr,hg,hh⟩ := T.cores
  obtain ⟨W,hW,hw,hn,hm,hcases⟩ := T.residual r hr hg hh
  have hcov : (∑ e ∈ b.edges, b.w e) ≤
      b.cost (cells W T.c) + ∑ i ∈ r, b.cost (cells (T.nb r i) T.c) := by
    apply b.cost_cover
    intro e h
    obtain ⟨⟨i,hi,ha⟩,j,hj,hb⟩ := he _ h
    have hclose : T.close i j :=
      ⟨_,ha,_,hb,P.mono (b.short _ h) (b.wt e h).2.le⟩
    rcases hcases _ hi _ hj hclose with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨⟨_,h1,ha⟩,_,h2,hb⟩
    exact Or.inr ⟨i,h1,⟨_,(hn _ h1).2.1,ha⟩,_,h2,hb⟩
  have hl := b.positive
  have hμ := b.pos
  have hχ : 0 ≤ b.χ := by linarith [b.one]
  have hM := T.nn
  have hd := (est.dense W hW).trans
    (mul_le_mul_of_nonneg_left hw (show 0 ≤ b.χ * (b.L/b.μ) by positivity))
  refine hcov.trans ((add_le_add hd (charge_paths est hr hn hm)).trans ?_)
  -- Separate nonnegative coefficients of the two kinds of charge.
  have ha : 0 ≤ b.χ * (b.L / b.μ) := by positivity
  have hz : 0 ≤ (b.L / b.μ)^2 := by positivity
  linarith only [mul_nonneg ha hM,mul_nonneg ha hl.le,mul_nonneg hz hM,mul_nonneg hz hl.le]

end ThinTrees.LS
