module

public import ThinTrees.FormTimeClasses

@[expose] public section

/-! # Trial and scan counts for the greedy construction

The two rational comparison matrices are computed once per active
scale. All remaining scans use these stored bits or the bins already
computed. Each unsuccessful crowding test makes one final scan. The
color loop may inspect all colors at each retained vertex.
-/

namespace ThinTrees.Form.Prices.Center
open Tour Finset Optimization BinScan

section Greedy
variable {V : Type} [LinearOrder V] [Fintype V]

def packVisits (a : V → V → Bool) : List V → ℕ
  | [] => 0
  | _ :: L => packVisits a L + (pack a L).card

def peelVisits (a : V → V → Bool) (N : ℕ) : ℕ → Finset V → ℕ
  | 0, _ => 0
  | l+1, B =>
    let A := crowded a N B
    Fintype.card V * (B.card+2) + if h : A.Nonempty then
      let C := neighbors a B (A.min' h)
      B.card + peelVisits a N l (B \ C)
    else 0

def paintVisits (a : V → V → Bool) (N : ℕ) : List V → ℕ
  | [] => 0
  | x :: L =>
    paintVisits a N L + (L.length + N*((neighbors a L.toFinset x).card+1))

theorem pack_visits (a : V → V → Bool) (L : List V) :
    packVisits a L ≤ L.length * Fintype.card V := by
  induction L with
  | nil => simp [packVisits]
  | cons x L ih =>
    rw [packVisits,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (card_le_univ _)

theorem peel_visits (a : V → V → Bool) (N l : ℕ) (B : Finset V) :
    peelVisits a N l B ≤ l*(Fintype.card V*(Fintype.card V+2)+Fintype.card V) := by
  induction l generalizing B with
  | zero => simp [peelVisits]
  | succ l ih =>
    have hs := card_le_univ B
    have hc := Nat.mul_le_mul_left (Fintype.card V) (Nat.add_le_add_right hs 2)
    rw [Nat.succ_mul]
    simp only [peelVisits]
    split
    · rename_i h
      have := ih (B \ neighbors a B ((crowded a N B).min' h))
      omega
    omega

theorem paint_visits (a : V → V → Bool) (N : ℕ) (L : List V) (h : L.Nodup) :
    paintVisits a N L ≤ L.length * (Fintype.card V + N*(Fintype.card V+1)) := by
  induction L with
  | nil => simp [paintVisits]
  | cons x L ih =>
    have hh := (List.nodup_cons.mp h).2
    rw [paintVisits,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih hh) (Nat.add_le_add hh.length_le_card
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ _) 1)))

end Greedy

variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P} {L : List P.Edge}

abbrev Job (n : ℕ) := Bool × Vertex n × Vertex n

def value (R : Data P) (j : ℤ) (id : Job n) :=
  distQ R id.2.1 id.2.2 - if id.1 then 1 / (64 * (up t 1 12:ℚ)) * power j else 1000 * power j

def unit (n t b : ℕ) := distCost n t b + 1200 + t + 4*priceCost n t b

theorem active_bound (R : Data P) (b : ℕ) : (active R b).card ≤ t*n :=
  card_image_le.trans ((card_le_univ _).trans P.edge_count)

theorem power_bound (R : Data P) {j : ℤ} (hj : j ∈ active R b) : j ∈ indices (priceCost n t b) := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hj
  exact Represents.index _ _

theorem matrix_entry (h : Represents R Q b) {j : ℤ} (hj : j ∈ active R b) (id : Job n) :
    Work (input R) (unit n t b) (value R j id) := by
  have hp : Work (input R) (5+4*priceCost n t b) (power j) := power_work (power_bound _ hj)
  have hu : up t 1 12 ≤ t := (power_limit (by decide) (by decide) t).1
  rw [value]
  split
  · have h₁ : Work (input R) 65 64 := by simpa using (Work.nat (I := input R) 64)
    exact ((h.dist_work _ _).sub ((Work.one.div (h₁.mul (Work.nat _))).mul hp)).mono
      (by unfold unit; omega)
  have h₂ : Work (input R) 1001 1000 := by simpa using (Work.nat (I := input R) 1000)
  exact ((h.dist_work _ _).sub (h₂.mul hp)).mono (by unfold unit; omega)

theorem matrix_sign (R : Data P) (j : ℤ) (u v : Vertex n) :
    (tight R j u v = true ↔ value R j (true,u,v) ≤ 0) ∧
    (close R j u v = true ↔ value R j (false,u,v) ≤ 0) := by
  simp [tight,close,value]

/-- Charge an entire enumeration of the records for each vertex and
color, allowing for endpoint construction and first-incident searches. -/
def scaleCost (R : Data P) (b : ℕ) (L : List P.Edge) (j : ℤ) :=
  let A := (points R b j).sort (· ≤ ·)
  let X := (compute R b j).2.sort (· ≤ ·)
  Fintype.card (Job n) * (unit n t b+1) +
    (n+1)*((quotaQ t+1)*(L.length+1)+2) +
    packVisits (tight R j) A +
    peelVisits (close R j) (quotaQ t) (n+1) (centers R b j) +
    paintVisits (close R j) (quotaQ t) X

def envelope (v N E a : ℕ) :=
  2*(v*v)*(a+1) + v*((N+1)*(E+1)+2) + v*v +
    v*(v*(v+2)+v) + v*(v+N*(v+1))

theorem scale_bound (R : Data P) (b : ℕ) (hd : L.Nodup) (j : ℤ) :
    scaleCost R b L j ≤ envelope (n+1) (quotaQ t) (t*n) (unit n t b) := by
  have hv : Fintype.card (Vertex n) = n+1 := Fintype.card_fin _
  have hm := hd.length_le_card.trans P.edge_count
  have ha := pack_visits (tight R j) ((points R b j).sort (· ≤ ·))
  have he := peel_visits (close R j) (quotaQ t) (n+1) (centers R b j)
  have hx := paint_visits (close R j) (quotaQ t) ((compute R b j).2.sort (· ≤ ·)) (sort_nodup _ _)
  have hp := card_le_univ (points R b j)
  have hc := card_le_univ (compute R b j).2
  simp only [hv,length_sort] at ha he hx hp hc
  simp only [scaleCost,envelope,Job,Fintype.card_prod,Fintype.card_bool,hv]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add le_rfl (by gcongr)) (ha.trans (Nat.mul_le_mul_right _ hp)))
      he) (hx.trans (Nat.mul_le_mul_right _ hc))

def bound (z : ℕ) :=
  (z*z) * envelope (z+1) (640000000*z) (z*z) (unit z z (Refined.testBits z))

theorem poly : Time.Poly bound := by
  have a := Time.Poly.id
  have n := a.add (.const 1)
  have q := (Time.Poly.const 640000000).mul a
  have e := a.mul a
  have u := ((dist_poly.add (.const 1200)).add a).add ((Time.Poly.const 4).mul price_poly)
  have v := ((Time.Poly.const 2).mul (n.mul n)).mul (u.add (.const 1))
  have w := n.mul (((q.add (.const 1)).mul (e.add (.const 1))).add (.const 2))
  have s := n.mul ((n.mul (n.add (.const 2))).add n)
  exact e.mul ((((v.add w).add (n.mul n)).add s).add (n.mul (n.add (q.mul (n.add (.const 1))))))

theorem aggregate (R : Data P) (hd : L.Nodup) (hn : n ≤ z) (ht : t ≤ z)
    (hb : b ≤ Refined.testBits z) :
    ∑ j ∈ active R b, scaleCost R b L j ≤ bound z := by
  have hq : quotaQ t ≤ 640000000*z := Nat.mul_le_mul_left _
    ((power_limit (by decide) (by decide) t).1.trans ht)
  have hc := (active_bound R b).trans (Nat.mul_le_mul ht hn)
  have hu : unit n t b ≤ unit z z (Refined.testBits z) := by
    unfold unit distCost priceCost diagCost
    gcongr
  apply le_trans (sum_le_sum (fun j _ => scale_bound R b hd j))
  rw [sum_const,smul_eq_mul]
  unfold bound envelope
  gcongr

end ThinTrees.Form.Prices.Center
