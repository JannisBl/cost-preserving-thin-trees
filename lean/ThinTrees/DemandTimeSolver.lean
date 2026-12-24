module

public import ThinTrees.DemandTimeBasis
public import ThinTrees.DemandTime
public import ThinTrees.FormTests

@[expose] public section

/-! # Numerical sizes of the actual deletion LP calls, Section 2.4

Bound every solve in the deletion scan, including feasible optima that
turn out too expensive. If the scan stops with a violated inequality,
its returned vector is one of those optima and the bound applies
directly to the deterministic threshold, bill and ordering procedure.
-/

namespace ThinTrees.Site.Demand
open Finset Optimization

variable {n m t N : ℕ} {P : Site n m} {V R : Type} [Fintype V] [Fintype R]

/-- A padded sparse encoding. Each occurrence has space for a column
index and a separator. Each row has a sense and a one-bit right side. -/
def Table.length (L : Table V R) :=
  Fintype.card V + Fintype.card R + 2 +
    (∑ v, ((L.price v).size + 1)) +
    ∑ i, (2+((L.rows i).left.length+(L.rows i).right.length)*(Fintype.card V+1))

def readBound (d a t w : ℕ) :=
  d + a + 2 + d*(t+1) + a*(2+w*(d+1))

theorem Table.length_le (L : Table V R) {d a t w : ℕ}
    (hd : Fintype.card V ≤ d) (ha : Fintype.card R ≤ a)
    (hp : ∀ v, L.price v ≤ t)
    (hw : ∀ i, (L.rows i).left.length+(L.rows i).right.length ≤ w) :
    L.length ≤ readBound d a t w := by
  have h (v) : (L.price v).size + 1 ≤ t+1 :=
    Nat.succ_le_succ ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (hp v))
  have h' (i) : 2+((L.rows i).left.length+(L.rows i).right.length)*(Fintype.card V+1) ≤
      2+w*(d+1) := Nat.add_le_add_left (Nat.mul_le_mul (hw i) (Nat.succ_le_succ hd)) _
  have hv := sum_le_sum (s := univ) (fun v _ => h v)
  have hr := sum_le_sum (s := univ) (fun i _ => h' i)
  rw [sum_const,card_univ,smul_eq_mul] at hv hr
  exact Nat.add_le_add (Nat.add_le_add (by omega)
    (hv.trans (Nat.mul_le_mul_right _ hd))) (hr.trans (Nat.mul_le_mul_right _ ha))

omit [Fintype R] in
theorem Table.objective_work (L : Table V R) {x : V → ℚ} {d b : ℕ}
    (hd : Fintype.card V ≤ d) (hp : ∀ v, L.price v ≤ b) (hx : ∀ v, Bits b (x v)) :
    Work (fun y => ∃ v, y = x v) (1+d*((b+1)+(b+1)+1+1)) (L.value x) := by
  unfold Table.value
  refine (Work.sum _ _ (a := (b+1)+(b+1)+1) ?_).mono ?_
  · intro v _
    exact ((Work.nat _).mono (Nat.succ_le_succ (hp v))).mul (.read ⟨v,rfl⟩ (hx v))
  rw [card_univ]
  gcongr

theorem scanLP_output (lp : Table.Solver) (M : Demand P N) (A : Tails P t)
    (l : List (Deleted P)) {D : Deleted P} {x : Vector P}
    (he : (scanLP lp M A l).2 = some (D,x)) :
    lp.run (instanceLP M A D) = some x := by
  induction l with
  | nil => simp [scanLP] at he
  | cons E l ih =>
    rw [scanLP] at he
    cases h : query lp M A E with
    | none =>
      rw [h] at he
      exact ih he
    | some y =>
      rw [h] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp only [query] at h
      split at h
      · contradiction
      rename_i z hz
      split at h
      · exact hz.trans h
      contradiction

end ThinTrees.Site.Demand

namespace ThinTrees.Refined
open Site.Demand Site.Demand.Rounding Finset Optimization

variable {n m t N z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def deletionInput (z : ℕ) := readBound (columns z) (rows z) (z+1) (z*z+6)
def deletionWidth (z : ℕ) := z+z*z+1 + Table.basisWidth (columns z) (z*z+6)
def deletionValue (z : ℕ) :=
  let b := deletionWidth z
  1 + columns z * ((b+1)+(b+1)+1+1)
def deletionScores (z : ℕ) :=
  evaluations (deletionWidth z) (deletionWidth z) (deletionWidth z) (deletionWidth z)

def deletionBudget (z : ℕ) :=
  deletionInput z + deletionWidth z + deletionValue z +
    (z*z+deletionWidth z) + radiusWidth (deletionWidth z) + deletionScores z

theorem deletionWidth_poly : Time.Poly deletionWidth :=
  .add (.add (.add .id (.mul .id .id)) (.const 1))
    (Table.basisWidth_poly columns_poly (.add (.mul .id .id) (.const 6)))

theorem deletionBudget_poly : Time.Poly deletionBudget := by
  have hi : Time.Poly deletionInput := by
    unfold deletionInput readBound
    repeat' first | exact columns_poly | exact rows_poly | exact Time.Poly.id
                  | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul
  have hd := deletionWidth_poly
  have hv : Time.Poly deletionValue :=
    .add (.const 1) (.mul columns_poly (.add (.add
      (.add (hd.add (.const 1)) (hd.add (.const 1))) (.const 1)) (.const 1)))
  have hr : Time.Poly radiusWidth := by
    unfold radiusWidth pointWidth
    repeat' first | exact Time.Poly.id | exact Time.Poly.const _
                  | apply Time.Poly.add | apply Time.Poly.mul
  exact .add (.add (.add (.add (hi.add hd) hv) (.add (.mul .id .id) hd)) (hr.comp hd))
    (evaluations_poly.comp hd)

structure DeletionSizes (A : Refined T) (i : Fin A.q) (M : Site.Demand (A.site i) N)
    (R : Site.Tails (A.site i) t) (lp : Table.BasicSolver) (z : ℕ) : Prop where
  calls : (scanLP lp.toSolver M R (order (A.site i))).1 ≤ z+2
  input : ∀ D, (instanceLP M R D).length ≤ deletionInput z
  threshold : Bits (deletionWidth z) (rationalFactor t N)
  output : ∀ D y, lp.run (instanceLP M R D) = some y →
    (∀ v, Bits (deletionWidth z) (y v)) ∧
      Work (fun a => ∃ v, a = y v) (deletionValue z) ((instanceLP M R D).value y)
  violation : ∀ D y, (scanLP lp.toSolver M R (order (A.site i))).2 = some (D,y) →
    D.card ≤ 1 ∧ Witness M R D y ∧ lp.run (instanceLP M R D) = some y ∧
    (∀ v, Bits (deletionWidth z) (y v)) ∧
    (∀ j, Bits (z*z+deletionWidth z)
      (-((longer M R D y j).card:ℚ) * dist M R D y j)) ∧
    ∀ hN : 0 < N,
      let C := M.centers R D
      let s := scale M R D y hN
      let r := radius y C D s t
      let S := candidates y C s
      Bits (radiusWidth (deletionWidth z)) r ∧
      (∀ u ∈ S, Bits (radiusWidth (deletionWidth z)) u ∧
        Bits (binaryBill (A.site i).rank.succ (A.site i).ne (deletionWidth z)) (bill y C D t u)) ∧
      (∀ J a, Bits (scores (A.site i).rank.succ (A.site i).ne (deletionWidth z))
        (Greedy.score (Metric.events (A.site i) D) (fun k => (windows y k).active C r)
          (fun k => (windows y k).fee r (fees (A.site i) t k)) J a)) ∧
      S.card * binaryBill (A.site i).rank.succ (A.site i).ne (deletionWidth z) +
        probes C.card C.card * scores (A.site i).rank.succ (A.site i).ne (deletionWidth z) ≤
          deletionScores z

theorem score_limit {d a b N : ℕ} (hd : d ≤ b) (ha : a ≤ b) (hn : N ≤ b) :
    evaluations d a N b ≤ evaluations b b b b := by
  unfold evaluations radiusCount binaryBill scores chargeCost
  dsimp only
  gcongr

theorem width_limit (z : ℕ) : z + z*z + 1 ≤ deletionWidth z := Nat.le_add_right _ _

set_option maxHeartbeats 300000 in
theorem deletion_sizes (A : Refined T) (i : Fin A.q) (M : Site.Demand (A.site i) N)
    (R : Site.Tails (A.site i) t) (lp : Table.BasicSolver) (hz : n+t ≤ z) :
    A.DeletionSizes i M R lp z := by
  have hn : n ≤ z := by omega
  have ht : t ≤ z := by omega
  have hsz := A.program_size i hn ht M R
  have hd := (A.local_sizes i).1.trans hn
  have he := (A.local_sizes i).2.trans (Nat.mul_le_mul ht hn)
  have hN := M.number_le.trans he
  have hb : z+1 ≤ deletionWidth z := (Nat.succ_le_succ (Nat.le_add_right _ _)).trans (width_limit z)
  have hout (D y) (hy : lp.run (instanceLP M R D) = some y) :
      (∀ v, Bits (deletionWidth z) (y v)) ∧
        Work (fun a => ∃ v, a = y v) (deletionValue z) ((instanceLP M R D).value y) := by
    obtain ⟨hc,_,hp,hw⟩ := hsz D
    have h (v) : Bits (deletionWidth z) (y v) :=
      (lp.output hy hc hw v).mono (Nat.le_add_left _ _)
    exact ⟨h,Table.objective_work (instanceLP M R D) hc (fun v => (hp v).trans hb) h⟩
  have hscan := scanLP_spec lp.toSolver M R (order (A.site i))
  refine ⟨hscan.1.trans ?_,fun D => ?_,?_,hout,?_⟩
  · simp [order]; omega
  · obtain ⟨hc,hr,hp,hw⟩ := hsz D
    exact Table.length_le (instanceLP M R D) hc hr hp hw
  · have h₁ := (power_limit (a := 1) (u := 3) (by decide) (by decide) t).1.trans ht
    have h₂ := (power_limit (a := 1) (u := 2) (by decide) (by decide) N).1.trans hN
    exact (((Bits.natural _).mono h₁).div ((Bits.natural _).mono h₂)).mono
      ((Nat.le_succ _).trans (width_limit z))
  intro D y hh
  have hy := scanLP_output lp.toSolver M R (order (A.site i)) hh
  have hx := (hout D y hy).1
  have hw := hscan.2
  rw [hh] at hw
  refine ⟨(order_spec D).mp hw.1,hw.2,hy,hx,fun j =>
    (threshold_bits M R D hx j).mono (Nat.add_le_add_right hN _),fun h => ?_⟩
  have htb := (Bits.natural t).mono ((Nat.le_succ_of_le ht).trans hb)
  obtain ⟨_,hr,_,hs,_⟩ := chosen_radius M R D hx h hw.2 htb
  have hpos : 1 ≤ deletionWidth z := (Nat.succ_le_succ (Nat.zero_le z)).trans hb
  refine ⟨hr,hs,fun J a => (score_bits D hpos y (M.centers R D) _ htb J a).bits,
    (evaluation_count M R D y (scale M R D y h) (deletionWidth z)).trans ?_⟩
  have he' : z*z ≤ deletionWidth z := (Nat.le_add_left _ z).trans ((Nat.le_succ _).trans (width_limit z))
  have hl := hN.trans he'
  have hu := he.trans he'
  have hv := (Nat.succ_le_succ hd).trans hb
  exact score_limit hv hu hl

end ThinTrees.Refined
