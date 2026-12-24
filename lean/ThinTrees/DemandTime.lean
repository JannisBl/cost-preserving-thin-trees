module

public import ThinTrees.DemandAlgorithm
public import ThinTrees.TimePoly

@[expose] public section

/-! # Sizes of the computations following a failed sparse LP

The binary width parameter b bounds the LP coordinates and the integer
multiplicity t. All radius endpoints, comparison scores, and conditional
expectations have bounds in b, the number of sites, links and demands.
In particular the arithmetic charge need not grow linearly with t.
-/

namespace ThinTrees.Site.Demand.Rounding
open Finset Optimization

variable {n m N t b : ℕ} {P : Site n m} (M : Demand P N) (A : Tails P t)
  (D : Deleted P) {x : Vector P} (hx : ∀ i, Bits b (x i))

def pointWidth (b : ℕ) := 2*b+10
def radiusWidth (b : ℕ) := pointWidth b + pointWidth b + 1 + 2
def radiusCount (d N : ℕ) :=
  let k := 2+4*d*N
  k+k*k

include hx in
theorem threshold_bits (i : Fin N) :
    Bits (N+b) (-((longer M A D x i).card:ℚ) * dist M A D x i) := by
  have hn : (longer M A D x i).card ≤ N := by simpa using card_le_univ (longer M A D x i)
  exact ((Bits.natural _).mono hn).neg.mul (hx _)

include hx in
theorem scale_bits (hN : 0 < N) : Bits (b+8) (scale M A D x hN) :=
  (hx _).div (show Bits 8 8 by simpa using Bits.natural 8)

include hx in
theorem point_bits (C : Deleted P) {R : ℚ} (hr : Bits (b+8) R)
    {q : ℚ} (hq : q ∈ points x C R) : Bits (pointWidth b) q := by
  have h2 : Bits 2 2 := by simpa using Bits.natural 2
  simp only [points,mem_insert,mem_union,mem_image] at hq
  rcases hq with rfl|rfl|⟨⟨i,j⟩,_,rfl⟩|⟨⟨i,j⟩,_,rfl⟩
  · exact hr.mono (by unfold pointWidth; omega)
  · exact (h2.mul hr).mono (by unfold pointWidth; omega)
  · exact ((hx _).sub ((hx _).div h2)).mono (by unfold pointWidth; omega)
  · exact ((hx _).add ((hx _).div h2)).mono (by unfold pointWidth; omega)

include hx in
theorem candidate_bits (C : Deleted P) {R : ℚ} (hr : Bits (b+8) R)
    {q : ℚ} (hq : q ∈ candidates x C R) : Bits (radiusWidth b) q := by
  rcases mem_union.mp (mem_filter.mp hq).1 with hh|hh
  · exact (point_bits hx C hr hh).mono (by unfold radiusWidth; omega)
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hh
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  exact ((point_bits hx C hr hi).add (point_bits hx C hr hj)).div
    (show Bits 2 2 by simpa using Bits.natural 2)

def binaryBill (d e b : ℕ) :=
  (1+e*(chargeCost d+1)) + (b+1 + (1+d*(chargeCost d+1)) + 1) + 1

def scores (d e b : ℕ) := 1+(e+d)*(1+d*(b+1+1)+(d+1)+1+(b+1)+1)

/-- At most radiusCount bill evaluations, followed by at most d²
conditional scores. Each score sums over at most e+d pending events. -/
def evaluations (d e N b : ℕ) :=
  radiusCount d N * binaryBill d e b + d*d*scores d e b

theorem evaluations_poly : Time.Poly (fun s => evaluations s s s s) := by
  unfold evaluations radiusCount binaryBill chargeCost scores
  dsimp only
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

private theorem allow_t {a : ℕ} {v : ℚ} (hw : Work (fun _ => False) a v) :
    Work (fun q => q = t) a v := by
  induction hw with
  | read h _ => exact h.elim
  | lit p => exact Work.lit _
  | add _ _ hx hy => exact hx.add hy
  | sub _ _ hx hy => exact hx.sub hy
  | mul _ _ hx hy => exact hx.mul hy
  | div _ _ hx hy => exact hx.div hy
  | mono _ hh h => exact h.mono hh

theorem bill_bits (x : Vector P) (C : Deleted P) (r : ℚ) (ht : Bits b (t:ℚ)) :
    Work (fun q => q = t) (binaryBill (P.rank+1) P.ne b) (bill x C D t r) := by
  have ha : (Metric.live P D).card ≤ P.ne := by simpa using card_le_univ (Metric.live P D)
  have hb : Dᶜ.card ≤ P.rank+1 := by simpa using card_le_univ Dᶜ
  have hc (W : QWindow (P.rank+1)) :
      Work (fun q => q = t) (chargeCost (P.rank+1)) (W.charge C r) := by
    exact allow_t (W.charge_work C r)
  unfold bill binaryBill
  apply Work.add
  · exact (Work.sum _ _ (fun e _ => hc (edge x e))).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)
  apply (Work.read (I := fun q => q = t) rfl ht).mul
  exact (Work.sum _ _ (fun i _ => hc (site x i))).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)

theorem score_bits (hb : 1 ≤ b) (x : Vector P) (C : Deleted P) (r : ℚ) (ht : Bits b (t:ℚ))
    (S : Deleted P) (a : Fin (P.rank+1)) :
    let I := Metric.events P D
    let E := fun i => (windows x i).active C r
    let z := fun i => (windows x i).fee r (fees P t i)
    Work (fun q => q = t) (scores (P.rank+1) P.ne b) (Greedy.score I E z S a) := by
  intro I E z
  let d := P.rank+1
  have hI : I.card ≤ P.ne+d := by
    have h := card_le_univ I
    simpa [d] using h
  have hE (i) : (E i).card ≤ d := by simpa [d] using card_le_univ (E i)
  have hz i j : Work (fun q => q = t) (b+1) (z i j:ℚ) := by
    have h0 : Work (fun q => q = t) (b+1) 0 := by
      simpa using (Work.nat (I := fun q => q = t) 0).mono (b := b+1) (by omega)
    have h1 : Work (fun q => q = t) (b+1) 1 := by
      exact Work.one.mono (by omega)
    unfold z QWindow.fee
    split
    · cases i
      · simpa [fees] using h1
      · exact Work.read rfl ht
    simpa using h0
  let J := Greedy.pending I E S
  have hj : J.card ≤ P.ne+d := (card_filter_le _ _).trans hI
  refine (Work.sum J _ (a := 1+d*(b+1+1)+(d+1)+1+(b+1)) ?_).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
  intro i _
  split
  · exact (hz i a).mono (by omega)
  have hsum := Work.sum (E i) (fun j => (z i j:ℚ)) (fun j _ => hz i j)
  exact (hsum.div (Work.nat (E i).card)).mono (by
    refine le_trans ?_ (Nat.le_add_right _ _)
    have := hE i
    gcongr)

include hx in
theorem chosen_radius (hN : 0 < N) (hw : Witness M A D x)
    (ht : Bits b (t:ℚ)) :
    let C := M.centers A D
    let R := scale M A D x hN
    let r := radius x C D R t
    let S := candidates x C R
    r ∈ S ∧ Bits (radiusWidth b) r ∧ S.card ≤ radiusCount (P.rank+1) N ∧
    (∀ q ∈ S, Bits (radiusWidth b) q ∧ Bits (binaryBill (P.rank+1) P.ne b) (bill x C D t q)) ∧
    (∀ q ∈ S, bill x C D t r ≤ bill x C D t q) := by
  intro C R r S
  have hC : C.card ≤ 2*N := centers_card
  have hr : Bits (b+8) R := scale_bits M A D hx hN
  have hp := (threshold_spec M A D x hN hw.2.1).1
  have hm : r ∈ S := (radius_spec x C D R hN hC hw.1 hp hw.2.2).1
  exact ⟨hm,candidate_bits hx C hr hm,candidates_count x C R hC,
    fun q hq => ⟨candidate_bits hx C hr hq,(bill_bits D x C q ht).bits⟩,
    (cheapest_spec S (bill x C D t) ⟨_,hm⟩).2⟩

/-- Number of scores tested by the ordered greedy permutation,
including the scores for all ties before applying the fixed ordering. -/
def probes : ℕ → ℕ → ℕ
  | 0,_ => 0
  | _+1,0 => 0
  | k+1,s+1 => (s+1) + probes k s

theorem probes_le (k s : ℕ) : probes k s ≤ k*s := by
  induction k generalizing s with
  | zero => simp [probes]
  | succ k ih =>
    cases s with
    | zero => simp [probes]
    | succ s =>
      rw [probes,Nat.succ_mul,add_comm _ (s+1)]
      exact Nat.add_le_add_left ((ih s).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))) _

theorem evaluation_count (x : Vector P) (R : ℚ) (b : ℕ) :
    let C := M.centers A D
    let d := P.rank+1
    (candidates x C R).card * binaryBill d P.ne b +
      probes C.card C.card * scores d P.ne b ≤ evaluations d P.ne N b := by
  intro C d
  have hc : C.card ≤ d := by simpa [d] using card_le_univ C
  have hp : probes C.card C.card ≤ d*d :=
    (probes_le _ _).trans (Nat.mul_le_mul hc hc)
  have hn : (candidates x C R).card ≤ radiusCount d N :=
    candidates_count x C R (centers_card (M := M) (A := A) (D := D))
  unfold evaluations
  gcongr

/-- Tabulate a conditional score for each possible next center before
choosing the least minimizer. The accompanying count is accumulated
only along the chosen prefix. -/
def measured {d : ℕ} {ι : Type} (I : Finset ι) (E : ι → Finset (Fin d))
    (z : ι → Fin d → ℕ) :
    ℕ → Finset (Fin d) → Equiv.Perm (Fin d) → ℕ × Equiv.Perm (Fin d)
  | 0, _, π => (0,π)
  | k+1, S, π =>
    if h : S.Nonempty then
      let a := Greedy.least S h (Greedy.score I E z S)
      let b := Greedy.least S h π
      let tail := measured I E z k (S.erase a) (π * Equiv.swap a b)
      (S.card + tail.1,tail.2)
    else (0,π)

theorem measured_spec {d : ℕ} {ι : Type} (I : Finset ι) (E : ι → Finset (Fin d))
    (z : ι → Fin d → ℕ) (k : ℕ) (S : Finset (Fin d)) (π : Equiv.Perm (Fin d)) :
    measured I E z k S π = (probes k S.card,Greedy.arrange I E z k S π) := by
  induction k generalizing S π with
  | zero => rfl
  | succ k ih =>
    rw [measured,Greedy.arrange]
    split
    · rename_i h
      have ha := (Greedy.least_spec S h (Greedy.score I E z S)).1
      simp only [ih,card_erase_of_mem ha]
      have hp := card_pos.mpr h
      cases hc : S.card with
      | zero => omega
      | succ s => rfl
    · rename_i h
      rw [not_nonempty_iff_eq_empty.mp h]
      rfl

theorem order_count (x : Vector P) (r : ℚ) :
    let C := M.centers A D
    let I := Metric.events P D
    let E := fun i => (windows x i).active C r
    let z := fun i => (windows x i).fee r (fees P t i)
    measured I E z C.card C 1 = (probes C.card C.card,arrange x C D r t) :=
  measured_spec _ _ _ _ _ _

end ThinTrees.Site.Demand.Rounding
