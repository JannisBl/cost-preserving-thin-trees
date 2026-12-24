module

public import ThinTrees.BatchVerdict
public import ThinTrees.ResponseTime

@[expose] public section

/-! # The rational branch test, response and payoff guard -/

noncomputable section
namespace ThinTrees.Refined
open Form Finset Filter Topology
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} (R : Panel A.pool)

structure Favorable (t : ℕ) : Prop where
  gate : Gate t
  scale : ScaleOK t
  demand : Site.Demand.SmallLoss t
  prune : 205 * rate t ≤ 1/4

theorem favorable : ∀ᶠ t : ℕ in atTop, Favorable t := by
  have h : ∀ᶠ t : ℕ in atTop, 205 * rate t ≤ 1/4 :=
    (tendsto_const_nhds.mul rate_limit).eventually (ge_mem_nhds
      (show (205:ℝ)*0 < 1/4 by norm_num))
  filter_upwards [Site.tau_small, Site.saving,
    eventually_small (by norm_num : (0:ℝ) ≤ 640000000) markedFactor_nn,
    Site.Demand.small_loss,h] with t ht hk hs hd hp
  exact ⟨⟨ht.1,ht.2,hk.2⟩,hs,hd,hp⟩

theorem panelSize_le {b : ℕ} (hb : PanelBits R b) : panelSize R ≤ b := by
  apply Finset.sup_le
  intro k _
  apply Finset.sup_le
  intro i _
  apply Finset.sup_le
  intro j _
  exact max_le (Nat.clog_le_of_le_pow (hb k i j).1) (Nat.clog_le_of_le_pow (hb k i j).2)

theorem panelHeight (A : Refined T) (hn : 0 < n) {j : ℕ} {H : History A.pool}
    (hj : j ≤ rounds A.pool) (hv : ValidHistory H j) :
    ∀ k, Height (testBits (n+t)) (asBlocks (panel A.pool H j) k) := by
  rw [actual_panel]
  exact (query_size A.pool hn (by omega : n ≤ n+t) (by omega) hj
    (L := fun i => (H i).real) (p := fun i => (H i).cost)
    (fun i hi => (hv i hi).1) (first_spec A.pool).2.1 (first_spec A.pool).2.2).2.2.2

abbrev CheckedReply := Fault A ⊕ {r : Row A.pool // r.ValidAt ∧ accept R r = true}

variable (lp : Site.Demand.Table.Solver) (h : Gate t) (tail : ∀ i, Site.Tails (A.site i) t)
    (hn : 0 < n) (hQ : Test (asBlocks R))

def guarded {X : QMat n} (safe : Safe R X) : Option (CheckedReply R) :=
  if hh : accept R (rowQ R X) = true then
    some (.inr ⟨rowQ R X,(row_spec R hn h.pos safe).1,hh⟩)
  else none

theorem guarded_ok {X : QMat n} (safe : Safe R X) (hf : Favorable t) :
    guarded R h hn safe ≠ none := by
  rw [guarded,dite_eq_left ((row_spec R hn h.pos safe).2 hf.scale)]
  simp

def answer : Option (CheckedReply R) := by
  match he : violation R with
  | some u => exact guarded R h hn (tri_safe R hn h.pos hQ he)
  | none =>
    let ht := passed R he
    match checkMenu R lp h tail hn hQ ht with
    | .stop => exact none
    | .split w => exact some (.inl w)
    | .pass ok => exact guarded R h hn (metric_safe _ ok hQ hn h.pos)

theorem answer_ok (hf : Favorable t) : answer R lp h tail hn hQ ≠ none := by
  unfold answer
  split
  · exact guarded_ok _ _ _ _ hf
  dsimp only
  split
  · rename_i he
    exact (menu_ok _ _ _ _ _ _ _ hf.demand he).elim
  · simp
  exact guarded_ok _ _ _ _ hf

end ThinTrees.Refined
