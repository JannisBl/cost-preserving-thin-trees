module

public import ThinTrees.FormWidth
public import ThinTrees.DemandSearch

@[expose] public section

/-! # Matrix queries along a restarted run, including its last successful attempt -/

noncomputable section
namespace ThinTrees.Refined
open Form Site.Demand Finset

variable {n m t z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def dim (z : ℕ) := z * (z*z+1)
def degree (z : ℕ) := 1 + 3*roundLimit z z + 32*inverseRate z z
def testBits (z : ℕ) := Taylor.bits (Taylor.scale z z + (2*(z*z))^2) (dim z) (degree z)

theorem dim_poly : Time.Poly dim := .mul .id ((Time.Poly.id.mul .id).add (.const 1))

theorem degree_poly : Time.Poly degree :=
  .add (.add (.const 1) (.mul (.const 3) round_poly)) (.mul (.const 32) inverse_poly)

theorem scale_poly : Time.Poly (fun z => Taylor.scale z z) := by
  unfold Taylor.scale
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.pow | apply Time.Poly.add | apply Time.Poly.mul

theorem testBits_poly : Time.Poly testBits :=
  .add (.add (degree_poly.pow 2)
    (.mul (.add scale_poly (((Time.Poly.const 2).mul (.mul .id .id)).pow 2)) degree_poly))
    (.add dim_poly (.mul (.const 2) degree_poly))

theorem least_le (P : Pool T) {a : ℕ} (hn : n ≤ z) (ht : t ≤ z)
    (hmin : ∀ j, Taylor.Sufficient (margin n/budget T/4 * rounds P) (margin n/budget T) j →
      a ≤ j) : a ≤ degree z := by
  have hi : inverseRate n t ≤ inverseRate z z := by unfold inverseRate; gcongr
  have hr : roundLimit n t ≤ roundLimit z z := by unfold roundLimit; gcongr
  have hc : Nat.clog 2 (32*inverseRate n t) ≤ 32*inverseRate n t :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  apply (degree_le P hmin).trans
  unfold degree
  omega

def queryMatrix (P : Pool T) (a j : ℕ) (L : ℕ → Mat n) (p : ℕ → P.Edge → ℝ) :=
  let H := state (fun i => response (record P) (gamma t) (L i) (p i))
    (margin n / budget T / 4) (budget T) j
  Taylor.partialExp H (margin n / budget T / 4 * rounds P) a

/-- This includes a rejected query after j previously accepted rounds.
The bounds use only the original packing size, never a recursion on the
bit lengths of the preceding queries. -/
theorem query_size (P : Pool T) {a j : ℕ} (hn : 0 < n) (hn' : n ≤ z) (ht : t ≤ z)
    (hj : j ≤ rounds P) {L : ℕ → Mat n} {p : ℕ → P.Edge → ℝ}
    (hr : ∀ i < j, Valid (record P) (gamma t) (allowance t) (budget T) P.group
      ground T.load (L i) (p i))
    (hs : Taylor.Sufficient (margin n/budget T/4 * rounds P) (margin n/budget T) a)
    (hmin : ∀ u, Taylor.Sufficient (margin n/budget T/4 * rounds P) (margin n/budget T) u →
      a ≤ u) :
    let X := queryMatrix P a j L p
    a ≤ degree z ∧ Fintype.card (Fin n × Option P.Edge) ≤ dim z ∧
    Height (testBits z) X ∧ ∀ k, Height (testBits z) (normalized X k) := by
  have he := P.edge_count.trans (Nat.mul_le_mul ht hn')
  have hd : Fintype.card (Fin n × Option P.Edge) ≤ dim z := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,dim]
    gcongr
  have ha := least_le P hn' ht hmin
  have hh : Taylor.bits (Taylor.scale n t + (2*Fintype.card P.Edge)^2)
      (Fintype.card (Fin n × Option P.Edge)) a ≤ testBits z := by
    unfold testBits Taylor.bits Taylor.scale
    gcongr
  obtain ⟨h,h'⟩ := Taylor.test_height P hn hj hr hs
  exact ⟨ha,hd,h.weaken hh,fun k => (h' k).weaken hh⟩

/-- Each ball radius is attained by a vertex. Check both orientations
at every quotient. -/
abbrev BallJob (A : Refined T) := Fin (n+1) × Fin (n+1) × Fin A.q × Bool

def ballCount (z : ℕ) := (z+1)*((z+1)*(z*2))

theorem ball_jobs (A : Refined T) (hn : n ≤ z) : Fintype.card A.BallJob ≤ ballCount z := by
  simp only [BallJob,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ballCount]
  have := A.size.trans hn
  gcongr

/-- Test a pair of shores by integer arithmetic, including the
truncated subtraction for an empty complement. -/
def checkShores (P : Site n m) (t : ℕ) (U W : Finset (Fin (P.rank+1))) : Bool :=
  decide (Disjoint U W ∧ 1 ≤ U.card ∧ U.card ≤ W.card ∧
    ((P.between U W).card + t*((U ∪ W)ᶜ.card-1)) * up U.card 1 4 < up t 7 8 * U.card)

theorem checkShores_spec (P : Site n m) (t : ℕ) (U W : Finset (Fin (P.rank+1))) :
    checkShores P t U W = true ↔ P.Test t (tau t) U W := by
  rw [checkShores,decide_eq_true_eq,(power_parameters U.card).2.1,
    (power_parameters t).2.2.2.1,allowance]
  by_cases hu : 1 ≤ U.card
  · have hp : (0:ℝ) < ⌈(U.card:ℝ)^(1/4:ℝ)⌉₊ := by
      exact_mod_cast Nat.ceil_pos.mpr (by positivity : 0 < (U.card:ℝ)^(1/4:ℝ))
    constructor
    · rintro ⟨h,h',h'',hb⟩
      exact ⟨h,h',h'',(lt_div_iff₀ hp).mpr (by exact_mod_cast hb)⟩
    · intro h
      exact ⟨h.apart,h.pos,h.le,by exact_mod_cast (lt_div_iff₀ hp).mp h.bound⟩
  exact ⟨fun h => (hu h.2.1).elim,fun h => (hu h.pos).elim⟩

/-- This bounds the total number of calls on all the selected matchings
of one class. A matching of size zero incurs no charge. -/
theorem deletion_jobs (A : Refined T) (lp : Table.Solver) (N : Fin A.q → ℕ)
    (M : ∀ i, Site.Demand (A.site i) (N i)) (R : ∀ i, Site.Tails (A.site i) t) :
    (∑ i, if N i = 0 then 0 else (scanLP lp (M i) (R i) (order (A.site i))).1) ≤ 3*n := by
  have h (i : Fin A.q) : (if N i = 0 then 0 else
      (scanLP lp (M i) (R i) (order (A.site i))).1) ≤ (A.site i).rank + 2 := by
    split
    · omega
    simpa [order] using (scanLP_spec lp (M i) (R i) (order (A.site i))).1
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_add_distrib,A.rank,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have := A.size
  omega

end ThinTrees.Refined
