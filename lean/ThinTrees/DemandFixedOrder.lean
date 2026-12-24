module

public import ThinTrees.DemandMinBill

@[expose] public section

/-! # Rational greedy permutation, winning centers and omitted sites -/

namespace ThinTrees.Site.Demand.Rounding
open Finset
variable {n m t N : ℕ} {P : Site n m} (x : Vector P) (C D : Deleted P)
    (r : ℚ) (t : ℕ)

local notation "V" => Fin (P.rank+1)
local notation "E" => Fin P.ne ⊕ Fin (P.rank+1)

def windows : E → QWindow (P.rank+1) := Sum.elim (edge x) (site x)
def fees (P : Site n m) (t : ℕ) : Fin P.ne ⊕ Fin (P.rank+1) → ℕ := Sum.elim (fun _ => 1) (fun _ => t)

def arrange :=
  Greedy.arrange (Metric.events P D) (fun i => (windows x i).active C r)
    (fun i => (windows x i).fee r (fees P t i)) C.card C 1

theorem arranged : (vectorMetric P x).CondOrder C D r t (arrange x C D r t) := by
  have hh (i : E) : (windows x i).real = (vectorMetric P x).windows i := by
    cases i <;> simp [windows,Metric.windows,site_eq,edge_eq]
  have hz (i : E) : (fees P t i:ℝ) = Metric.weights P t i := by
    cases i <;> simp [fees,Metric.weights]
  have hπ := (Greedy.arrange_spec (Metric.events P D) (fun i => (windows x i).active C r)
    (fun i => (windows x i).fee r (fees P t i)) C.card C 1 le_rfl).1
  change Greedy.Picks (Metric.events P D) (fun i => (windows x i).active C r)
    (fun i c => ((windows x i).fee r (fees P t i) c:ℝ)) (arrange x C D r t) C at hπ
  simp only [QWindow.active_eq, QWindow.fee_eq, hh,hz] at hπ
  exact hπ

variable (π : Equiv.Perm (Fin (P.rank+1)))

def cluster (i : V) : Option V :=
  if h : ((site x i).active C r).Nonempty then
    some (Greedy.least _ h π) else none

theorem cluster_eq (i : V) :
    cluster x C r π i = (vectorMetric P x).cluster C r π i := by
  rw [cluster,QWindow.active_eq,site_eq]
  split
  · rename_i h
    exact ((Metric.cluster_eq _ _ _ _).mpr (Greedy.least_spec _ h π)).symm
  rename_i h
  simp [Metric.cluster,Metric.active,h]

def omitted (i : V) : Bool :=
  match cluster x C r π i with
  | none => false
  | some c => decide (r < high x i c)

theorem omitted_eq (i : V) :
    omitted x C r π i = true ↔ (vectorMetric P x).omits C r π i := by
  rw [omitted,cluster_eq,Metric.omits]
  cases (vectorMetric P x).cluster C r π i with
  | none => simp
  | some c => simp [← high_eq]

theorem round_bound : (vectorMetric P x).roundCost C D r (arrange x C D r t) t ≤
    (vectorMetric P x).bill C D t r := by
  let L := vectorMetric P x
  let π := arrange x C D r t
  let I := Metric.events P D
  let E' := fun i => (L.windows i).eligible C r
  let w := fun i => (L.windows i).weight r (Metric.weights P t i)
  let bad : E → ℝ := Sum.elim
    (fun e => if L.cutLink C r π e then (1:ℝ) else 0)
    (fun i => if L.omits C r π i then (t:ℝ) else 0)
  have hn (i : E) : 0 ≤ Metric.weights P t i := by cases i <;> simp [Metric.weights]
  have event (i : E) : bad i ≤ 0 ∨ ∃ c, Wins (E' i) π c ∧
      (r:ℝ) ∈ Set.Icc ((L.windows i).lower c) ((L.windows i).upper c) ∧
      bad i ≤ Metric.weights P t i := by
    cases i with
    | inl e =>
      by_cases h : L.cutLink C r π e
      · obtain ⟨c,hc,hr⟩ := L.link_event C r π e h
        exact Or.inr ⟨c,hc,hr,by simp [bad,Metric.weights,h]⟩
      exact Or.inl (by simp [bad,h])
    | inr i =>
      by_cases h : L.omits C r π i
      · obtain ⟨c,hc,hr⟩ := L.omit_event C r π i h
        exact Or.inr ⟨c,hc,hr,by simp [bad,Metric.weights,h]⟩
      exact Or.inl (by simp [bad,h])
  have hzero (i) (_ : i ∈ I) (he : E' i = ∅) : bad i ≤ 0 := by
    rcases event i with ha|⟨c,hc,_⟩
    · exact ha
    exact (notMem_empty c (he ▸ hc.1)).elim
  have hle (i) (_ : i ∈ I) (a) (ha : a ∈ E' i) (hf : ∀ b ∈ E' i, π a ≤ π b) :
      bad i ≤ w i a := by
    rcases event i with hb|⟨c,hc,hr,hb⟩
    · unfold w Window.weight
      split
      · exact hb.trans (hn i)
      exact hb
    obtain rfl := hc.unique ⟨ha,hf⟩
    unfold w Window.weight
    rw [ite_eq_left hr]
    exact hb
  have hπ : Greedy.Picks I E' w π C := arranged x C D r t
  have heq : Greedy.pending I E' C = I := filter_true_of_mem (fun _ _ => filter_subset _ _)
  have h := hπ.bound bad hzero hle
  unfold Greedy.potential at h
  rw [heq] at h
  have hb := h.trans (sum_le_sum fun i _ => (L.windows i).weight_expect C r _ (hn i))
  simp only [I,Metric.events,sum_disjSum,bad,Metric.windows,Metric.weights,Sum.elim_inl,
    Sum.elim_inr,one_mul] at hb
  rw [sum_boole,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (t:ℝ),← mul_sum] at hb
  exact hb

end ThinTrees.Site.Demand.Rounding
