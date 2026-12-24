module

public import ThinTrees.FormSchedule

@[expose] public section

/-! # Size of the adaptive metric programs and the finite ball checks -/

noncomputable section
namespace ThinTrees
open Form Finset Site.Demand

variable {n m N t z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

theorem Site.Demand.number_le {P : Site n m} (D : Site.Demand P N) : N ≤ P.ne := by
  have h := sum_le_sum (s := univ) fun e _ => D.twice e
  have he : ∑ e, (univ.filter (fun i => D.record i = e)).card = 2*N := by
    simpa [mul_comm] using sum_fiberwise univ D.record (fun _ => (1:ℕ))
  rw [he] at h
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  omega

namespace Refined

theorem local_sizes (A : Refined T) (i : Fin A.q) :
    (A.site i).rank ≤ n ∧ (A.site i).ne ≤ t*n := by
  constructor
  · exact (single_le_sum (f := fun j => (A.site j).rank)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq A.rank
  · apply le_trans _ A.pool.edge_count
    rw [Fintype.card_sigma]
    change (A.site i).ne ≤ ∑ j, Fintype.card (Fin (A.site j).ne)
    simp only [Fintype.card_fin]
    exact single_le_sum (f := fun j => (A.site j).ne)
      (fun _ _ => Nat.zero_le _) (mem_univ i)

def columns (z : ℕ) := (z+1)*(z+1) + (z*z+(z+1))
def rows (z : ℕ) :=
  let r := z+1
  r + (r*r + (r*(r*r) + (r + (z*z+1))))

theorem columns_poly : Time.Poly columns := by
  unfold columns
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem rows_poly : Time.Poly rows := by
  unfold rows; dsimp
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

/-- Includes link rows and the full length-normalization row, even
when labels or columns of the latter repeat. -/
theorem program_size (A : Refined T) (i : Fin A.q) (hn : n ≤ z) (ht : t ≤ z)
    (M : Site.Demand (A.site i) N) (R : Site.Tails (A.site i) t) (D : Deleted (A.site i)) :
    let P := A.site i
    let L := instanceLP M R D
    Fintype.card (Col (P.rank+1) P.ne) ≤ columns z ∧
    Fintype.card (Idx (P.rank+1) P.ne) ≤ rows z ∧
    (∀ v, L.price v ≤ z+1) ∧
    (∀ u, (L.rows u).left.length + (L.rows u).right.length ≤ z*z+6) := by
  obtain ⟨h,h',hp,hr⟩ := table_size M R D
  obtain ⟨a,b⟩ := A.local_sizes i
  have ha := a.trans hn
  have hb := b.trans (Nat.mul_le_mul ht hn)
  refine ⟨h.le.trans ?_,h'.le.trans ?_,fun v => (hp v).trans (Nat.succ_le_succ ht),
    fun u => (hr u).trans (Nat.add_le_add_right (M.number_le.trans hb) 6)⟩
  · unfold columns
    gcongr
  · simp only [rows]
    gcongr

def classCount (z : ℕ) := 640000000*z
def testCount (z : ℕ) := classCount z * (ballCount z + 3*z)
def loopCount (z : ℕ) := (z+1) * roundLimit z z * testCount z

theorem ball_poly : Time.Poly ballCount := by
  unfold ballCount
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.add | apply Time.Poly.mul

theorem testCount_poly : Time.Poly testCount :=
  .mul (.mul (.const 640000000) .id) (.add ball_poly (.mul (.const 3) .id))

theorem loop_poly : Time.Poly loopCount :=
  .mul (.mul (.add .id (.const 1)) round_poly) testCount_poly

theorem classes_le {P : Pool T} {Q : Blocks P} (F : Batch P Q 640000000) (ht : t ≤ z) :
    F.count ≤ classCount z := by
  have hg : gamma t ≤ z := by
    rw [← (power_parameters t).1]
    exact (power_limit (by decide) (by decide : 1 ≤ 12) t).1.trans ht
  exact (show F.count ≤ 640000000 * gamma t by exact_mod_cast F.few).trans
    (Nat.mul_le_mul_left _ hg)

theorem jobs_le (A : Refined T) {Q : Blocks A.pool} (F : Batch A.pool Q 640000000)
    (hn : n ≤ z) (ht : t ≤ z) (lp : Table.Solver)
    (N : Fin F.count → Fin A.q → ℕ)
    (M : ∀ j i, Site.Demand (A.site i) (N j i)) (R : ∀ i, Site.Tails (A.site i) t) :
    (∑ j, (Fintype.card A.BallJob +
      ∑ i, if N j i = 0 then 0 else (scanLP lp (M j i) (R i) (order (A.site i))).1))
      ≤ testCount z := by
  apply (sum_le_sum (s := univ) (fun j _ => Nat.add_le_add (A.ball_jobs hn)
    ((A.deletion_jobs lp (N j) (M j) R).trans (Nat.mul_le_mul_left 3 hn)))).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (classes_le F ht)

/-- The check over vertex pairs covers every radius, even when distances tie.
The failure is witnessed by an explicitly indexed job of the same list. -/
def shores (A : Refined T) (d : Fin (n+1) → Fin (n+1) → ℝ) (j : A.BallJob) :=
  let s := fun v => decide (d j.1 v ≤ d j.1 j.2.1)
  let P := A.site j.2.2.1
  (P.pureSites s j.2.2.2,P.pureSites s (!j.2.2.2))

def runBalls (A : Refined T) (d : Fin (n+1) → Fin (n+1) → ℝ) :=
  List.find? (fun j : A.BallJob =>
    checkShores (A.site j.2.2.1) t (A.shores d j).1 (A.shores d j).2)
    (univ : Finset A.BallJob).toList

theorem runBalls_spec (A : Refined T) {I : Type} [Fintype I]
    (M : Marked.Instance I (Fin A.q) (Fin (n+1))) (hm : A.pool.Marks M) (ha : M.A = T.load)
    (he : M.κ = (kappa t : ℝ)) (h : M.Geometry)
    (ht : 200 * (tau t : ℝ) ≤ t) (hk : 4 * (kappa t : ℝ) * Real.sqrt t ≤ tau t) :
    match A.runBalls M.d with
    | none => M.BallTests 100
    | some j => let i := j.2.2.1
                let u := A.shores M.d j
                A.BallTrigger M i u.1 u.2 ∧ (A.site i).Test t (tau t) u.1 u.2 := by
  unfold runBalls
  split
  · rename_i hnone
    rcases A.check_balls hm ha he h ht hk with ⟨i,U,W,⟨v,u,y,rfl,rfl⟩,test⟩ | ok
    · have hh := List.find?_eq_none.mp hnone (v,u,i,y) (by simp)
      have hh' := (checkShores_spec _ _ _ _).mpr test
      exact False.elim (hh hh')
    exact ok
  · rename_i j hj
    have ok := List.find?_some hj
    exact ⟨⟨j.1,j.2.1,j.2.2.2,rfl,rfl⟩,(checkShores_spec _ _ _ _).mp ok⟩

end Refined
end ThinTrees
