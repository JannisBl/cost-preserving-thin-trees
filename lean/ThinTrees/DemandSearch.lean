module

public import ThinTrees.DemandTable

@[expose] public section

/-! # The ordinary demand test followed by the single-site deletions -/

namespace ThinTrees.Site.Demand
open Finset Filter

variable {n m N t : ℕ} {P : Site n m} {G : Graph (n+1) m}
abbrev Vector (P : Site n m) := Col (P.rank+1) P.ne → ℚ
abbrev Deleted (P : Site n m) := Finset (Fin (P.rank+1))
variable (lp : Table.Solver) (M : Demand P N) (A : Tails P t)

def vectorMetric (P : Site n m) (x : Vector P) := unpack (P := P) (fun i => (x i:ℝ))

def query (D : Deleted P) : Option (Vector P) :=
  let T := instanceLP M A D
  match lp.run T with
  | none => none
  | some x => if T.value x < rationalFactor t N then some x else none

def Witness (D : Deleted P) (x : Vector P) : Prop :=
  let L := vectorMetric P x
  L.Feasible D ∧ L.length D M A = 1 ∧ L.cost D t < factor t N

theorem query_spec (D : Deleted P) :
    match query lp M A D with
    | none => M.Pass A D
    | some x => Witness M A D x := by
  have h := lp.spec (instanceLP M A D)
  simp only [query]
  cases hq : lp.run (instanceLP M A D) with
  | none =>
    rw [hq] at h
    exact fun L hf hn => (h (pack L) ((instance_fits M A D _).mpr ⟨hf,hn⟩)).elim
  | some x =>
    rw [hq] at h
    obtain ⟨hx,hb⟩ := (instance_fits M A D _).mp h.1
    dsimp only
    by_cases ht : (instanceLP M A D).value x < rationalFactor t N
    · rw [ite_eq_left ht]
      have hl := Rat.cast_lt (K := ℝ) |>.mpr ht
      rw [Table.cast,instance_cost,rationalFactor_eq] at hl
      exact ⟨hx,hb,hl⟩
    · rw [ite_eq_right ht]
      intro L hf hn
      have hu := h.2 (pack L) ((instance_fits M A D _).mpr ⟨hf,hn⟩)
      rw [instance_cost,pack_spec] at hu
      rw [← rationalFactor_eq]
      exact (Rat.cast_le.mpr (le_of_not_gt ht)).trans hu

def order (P : Site n m) : List (Deleted P) :=
  ∅ :: (List.finRange (P.rank+1)).map (fun i => {i})

theorem order_spec (D : Deleted P) : D ∈ order P ↔ D.card ≤ 1 := by
  simp only [order,List.mem_cons,List.mem_map,List.mem_finRange,true_and]
  rw [show D.card ≤ 1 ↔ D.card = 0 ∨ D.card = 1 by omega,card_eq_zero,card_eq_one]
  exact or_congr_right (exists_congr fun _ => eq_comm)

def scanLP : List (Deleted P) → ℕ × Option (Deleted P × Vector P)
  | [] => (0,none)
  | D :: l =>
    match query lp M A D with
    | some x => (1,some (D,x))
    | none =>
      let tail := scanLP l
      (tail.1 + 1,tail.2)

theorem scanLP_spec (l : List (Deleted P)) :
    let z := scanLP lp M A l
    z.1 ≤ l.length ∧ match z.2 with
      | none => ∀ D ∈ l, M.Pass A D
      | some (D,x) => D ∈ l ∧ Witness M A D x := by
  induction l with
  | nil => simp [scanLP]
  | cons D l ih =>
    have h := query_spec lp M A D
    simp only [scanLP,List.length_cons]
    cases he : query lp M A D with
    | some x =>
      rw [he] at h
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),List.mem_cons_self,h⟩
    | none =>
      rw [he] at h
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      have ht := ih.2
      cases he' : (scanLP lp M A l).2 with
      | none =>
        rw [he'] at ht
        exact List.forall_mem_cons.mpr ⟨h,ht⟩
      | some z =>
        obtain ⟨E,x⟩ := z
        rw [he'] at ht
        exact ⟨List.mem_cons_of_mem _ ht.1,ht.2⟩

theorem checkLP (hc : P.Compatible G) (hN : 0 < N)
    (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t) (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t) :
    let z := scanLP lp M A (order P)
    z.1 ≤ P.rank+2 ∧ match z.2 with
      | none => M.Passes A ∧ M.Certificate G t
      | some (D,x) => D.card ≤ 1 ∧ Witness M A D x ∧ ¬ M.Pass A D ∧
        ∃ U W, P.Test t (tau t) U W := by
  obtain ⟨hl,h⟩ := scanLP_spec lp M A (order P)
  refine ⟨by simpa [order] using hl,?_⟩
  cases he : (scanLP lp M A (order P)).2 with
  | none =>
    rw [he] at h
    have hpass : M.Passes A := fun D hd => h D ((order_spec D).mpr hd)
    exact ⟨hpass,hpass.certificate hc hN hk⟩
  | some z =>
    obtain ⟨D,x⟩ := z
    rw [he] at h
    have hd := (order_spec D).mp h.1
    have hbad : ¬ M.Pass A D := fun h' =>
      h.2.2.2.not_ge (h' _ h.2.1 h.2.2.1)
    obtain ⟨S,r,π,hS,hcost,hsep⟩ := round (M := M) (A := A) hN h.2.1 h.2.2.1 h.2.2.2
    exact ⟨hd,h.2,hbad,split_long hs ht hd hS hcost hsep⟩

theorem viaLP (hc : P.Compatible G) (hN : 0 < N)
    (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t) (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t)
    (solver : Table.Solver) :
    (∃ U W, P.Test t (tau t) U W) ∨ (M.Passes A ∧ M.Certificate G t) := by
  have h := (checkLP solver M A hc hN hs ht hk).2
  cases he : (scanLP solver M A (order P)).2 with
  | none => rw [he] at h; exact Or.inr h
  | some z =>
    obtain ⟨D,x⟩ := z
    rw [he] at h
    exact .inl h.2.2.2

theorem metric_programs (solver : Table.Solver) : ∀ᶠ t : ℕ in atTop, AllTests t := by
  filter_upwards [small_loss,tau_small] with t hs ht
  intro n m P G hc hp
  obtain ⟨A⟩ := tails hp
  have hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact (kappa_power ht.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht.1) (by norm_num)) (by norm_num))
  have hτ : (tau t:ℝ) ≤ t := by linarith [ht.2,Nat.cast_nonneg (α:=ℝ) (tau t)]
  exact ⟨A,fun hN M => viaLP M A hc hN hs hτ hk solver⟩

end ThinTrees.Site.Demand
