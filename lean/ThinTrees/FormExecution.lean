module

public import ThinTrees.FormScan
public import ThinTrees.FormOutput
public import ThinTrees.DemandAlgorithm

@[expose] public section

/-! # Accounting for unsuccessful and successful matrix runs together -/

noncomputable section
namespace ThinTrees.Refined
open Form Filter
open scoped Classical

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A B : Refined T} {k u : ℕ} {C K : ℝ}

/-- j successful answers and a failed test on the same matrix history. -/
def BreakAt (A : Refined T) (C : ℝ) (j : ℕ) (i : Fin A.q)
    (U W : Finset (Fin ((A.site i).rank+1))) : Prop :=
  let P := A.pool
  let ρ := margin n / budget T
  j < rounds P ∧ ∃ a, Taylor.Sufficient (ρ/4 * rounds P) ρ a ∧
    (∀ k, Taylor.Sufficient (ρ/4 * rounds P) ρ k → a ≤ k) ∧
    ∃ L p, (∀ v < j,
      Valid (record P) (gamma t) (allowance t) (budget T) P.group ground T.load (L v) (p v) ∧
      15*ρ/16 ≤ payoff
        (state (fun w => response (record P) (gamma t) (L w) (p w)) (ρ/4) (budget T) v)
        ((budget T)⁻¹ • response (record P) (gamma t) (L v) (p v))) ∧
    let Q := normalized (queryMatrix P a j L p)
    Test Q ∧ Triangle (totalTest Q) (eps T) ∧ ∃ (F : Batch A.pool Q C) (r : Fin F.count),
      A.Trigger (F.items r).geom.selection i U W

/-- The two counters record refinements and matrix queries respectively. -/
inductive Execution (C : ℝ) : Refined T → Refined T → ℕ → ℕ → Prop
  | finish (A : Refined T) (h : A.Finished) : Execution C A A 0 (rounds A.pool)
  | restart {A B : Refined T} {k u j : ℕ}
      (can : Site.CanSplit G t) (i : Fin A.q) {U W}
      (test : (A.site i).Test t (tau t) U W) (bad : A.BreakAt C j i U W)
      (tail : Execution C (A.replace can i test) B k u) :
      Execution C A B (k+1) (j+1+u)

theorem execute (A : Refined T) (hn : 0 < n)
    (can : Site.CanSplit G t) (tests : Site.Demand.AllTests t)
    (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t)
    (hs : Small t C K) (hK : 0 ≤ K) (hm : MarkedEstimate K) (hc : Centers C) :
    ∃ B k u, Execution C A B k u := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h := A.scheduled_trial tests can.large hk hn hs hK hm hc
  rcases attempt (record_psd A.pool) (Nat.cast_nonneg _)
      (by unfold margin; positivity) (budget_pos T) h with
      ok | ⟨a,ha,hmin,j,hj,L,p,hp,hQ,htri,F,r,i,U,W,cause,test⟩
  · exact ⟨A,0,_,.finish A ok⟩
  have bad : A.BreakAt C j i U W :=
    ⟨hj,a,ha,hmin,L,p,hp,hQ,htri,F,r,cause⟩
  obtain ⟨B,k,u,tail⟩ := execute (A.replace can i test) hn can tests hk hs hK hm hc
  exact ⟨B,_,_,.restart can i test bad tail⟩
termination_by n - A.q
decreasing_by
  have h := (A.replace can i test).size
  rw [replace_count] at h ⊢
  omega

theorem Execution.count (h : Execution C A B k u) :
    B.Finished ∧ B.q = A.q+k ∧ u ≤ (k+1)*roundLimit n t := by
  induction h with
  | finish D h => exact ⟨h,by simp,by simpa using rounds_le D.pool⟩
  | @restart D E l v j can i U W test bad tail ih =>
    rw [replace_count] at ih
    have ht : j+1 ≤ roundLimit n t :=
      (Nat.succ_le_of_lt bad.1).trans (rounds_le D.pool)
    refine ⟨ih.1,by omega,?_⟩
    rw [Nat.succ_mul,add_comm (j+1)]
    exact Nat.add_le_add ih.2.2 ht

theorem Execution.bounds (h : Execution C A B k u) {z : ℕ} (hn : n ≤ z) (ht : t ≤ z) :
    k ≤ n - A.q ∧ u ≤ (z+1)*roundLimit z z ∧ u * testCount z ≤ loopCount z := by
  obtain ⟨_,hq,hu⟩ := h.count
  have := B.size
  have h' : u ≤ (z+1)*roundLimit z z := by
    apply hu.trans
    have hle : k ≤ z := by omega
    unfold roundLimit inverseRate
    gcongr
  exact ⟨by omega,h',Nat.mul_le_mul_right _ h'⟩

/-- The large-size premise is uniform. The number of tests includes
failed prefixes, without assuming that the whole attempt completed. -/
theorem executions (nw : TreePackingTheorem) (lp : Site.Demand.Table.Solver) :
    ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ}, 0 < n → ∀ {G : Graph (n+1) m} {x : EdgeVec m}
    (T : Pack G x t), ∃ A B : Refined T, ∃ k u,
      Execution 640000000 A B k u ∧ k ≤ n - A.q ∧
      u ≤ (n+t+1)*roundLimit (n+t) (n+t) ∧ u * testCount (n+t) ≤ loopCount (n+t) := by
  obtain ⟨K,hK,hm⟩ := Marked.Instance.marked 100 (by norm_num)
  filter_upwards [eventually_small (by norm_num : (0:ℝ) ≤ 640000000) hK, Site.saving,
    Site.tau_small, Site.Demand.deterministic_tests lp] with t hsmall hk ht tests
  intro n m hn G x T
  obtain ⟨_,P,hs,hr,hb,hsub,hg⟩ := initial_sites nw hn ht.1 T
  obtain ⟨A⟩ := of_initial P hs hr hb hsub hg
  obtain ⟨B,k,u,run⟩ := A.execute hn (Site.canSplit nw ht.1 ht.2) tests hk.2 hsmall hK hm centers
  exact ⟨A,B,k,u,run,run.bounds (by omega) (by omega)⟩

/-- The matrix and pack handed to signing are extracted from the same
execution counted above. -/
theorem sized (nw : TreePackingTheorem) (lp : Site.Demand.Table.Solver) : SizedAuxiliary width := by
  have hlarge : ∀ᶠ t : ℕ in atTop, 205*rate t ≤ 1 := by
    exact (tendsto_const_nhds.mul rate_limit).eventually
      (ge_mem_nhds (show (205:ℝ)*0 < 1 by norm_num))
  refine ⟨205,by norm_num,?_⟩
  filter_upwards [executions nw lp,hlarge,eventually_ge_atTop 1] with t exec hlarge ht
  intro n m G x _ T
  cases n with
  | zero => exact ⟨t,le_rfl,sub_le_self _ (by positivity),empty_bundle T ht⟩
  | succ n =>
    obtain ⟨A,B,k,u,run,_⟩ := exec (by omega) T
    obtain ⟨p,d,_,_,_,prune⟩ := run.count.1.prune nw (by omega) ht hlarge
    exact ⟨retainedCount t p d,prune⟩

end ThinTrees.Refined
