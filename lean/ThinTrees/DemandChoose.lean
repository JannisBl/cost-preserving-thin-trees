module

public import ThinTrees.DemandSearch

@[expose] public section

/-! # Deterministic long demands and window charges for a failed LP

Maximize distance times the number of demands at least that long.
Ties are broken by the smallest demand label. All comparisons use
only the rational LP vector, and reciprocal ranks for the charges
are computed by finite counting.
-/

namespace ThinTrees.Site.Demand.Rounding
open Finset Optimization

variable {n m N t : ℕ} {P : Site n m} (M : Demand P N) (A : Tails P t)
  (D : Deleted P) (x : Vector P)

def dist (i : Fin N) : ℚ :=
  x (.inl (M.term A D i true,M.term A D i false))

def longer (i : Fin N) :=
  univ.filter fun j => dist M A D x i ≤ dist M A D x j

def threshold (hN : 0 < N) : Fin N :=
  Greedy.least univ ⟨⟨0,hN⟩,mem_univ _⟩
    (fun i => -((longer M A D x i).card:ℚ) * dist M A D x i)

def scale (hN : 0 < N) := dist M A D x (threshold M A D x hN)/8

theorem threshold_spec (hN : 0 < N) (hn : (vectorMetric P x).length D M A = 1) :
    let S := longer M A D x (threshold M A D x hN)
    let R : ℝ := scale M A D x hN
    0 < R ∧ S.Nonempty ∧
    (∀ i ∈ S, 8*R ≤ distance (vectorMetric P x) M A D i) ∧ 1 ≤ 8*H N*S.card*R := by
  let f := dist M A D x
  let g := fun i => -(f i:ℝ)
  let j := threshold M A D x hN
  intro S R
  have hp := H_pos hN
  have hn' : ∑ i, (f i:ℝ) = 1 := hn
  have hs : ∑ i, 1 / (index univ g i:ℝ) ≤ ∑ i, H N * (f i:ℝ) := by
    rw [← mul_sum,hn',mul_one]
    simpa using index_sum univ g
  have hu : (univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,mem_univ _⟩
  obtain ⟨i,hi,hle⟩ := exists_le_of_sum_le hu hs
  have hx : index univ g i = (longer M A D x i).card := by
    simp [index,g,longer,f]
  have hI : (0:ℝ) < index univ g i := by exact_mod_cast index_pos g hi
  have hbest : -((S.card):ℚ) * f j ≤ -((longer M A D x i).card:ℚ) * f i :=
    (Greedy.least_spec univ hu (fun k => -((longer M A D x k).card:ℚ) * f k)).2 i hi
  have hc := (Rat.cast_le (K := ℝ)).mpr hbest
  push_cast at hc
  rw [← hx] at hc
  have hval : 1 ≤ (H N*S.card)*(f j:ℝ) := by
    linarith only [(div_le_iff₀ hI).mp hle,mul_le_mul_of_nonneg_left hc hp.le]
  have hf : 0 < (f j:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le hval) (by positivity)
  have hr : R = (f j:ℝ)/8 := by simp [R,scale,f,j]
  rw [hr]
  refine ⟨by positivity,⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩,?_,by linarith⟩
  intro k hk
  have hv : (f j:ℝ) ≤ f k := Rat.cast_le.mpr (mem_filter.mp hk).2
  change 8*((f j:ℝ)/8) ≤ (f k:ℝ)
  linarith

structure QWindow (d : ℕ) where
  start : Fin d → ℚ
  lower : Fin d → ℚ
  upper : Fin d → ℚ

namespace QWindow
variable {d : ℕ} (W : QWindow d) (C : Finset (Fin d)) (r : ℚ)

def active := C.filter fun c => W.start c ≤ r

def charge := ∑ c ∈ C, if W.lower c ≤ r ∧ r ≤ W.upper c then
  1 / ((C.filter (fun j => W.start j ≤ W.start c)).card:ℚ) else 0

def fee (z : ℕ) (c : Fin d) := if W.lower c ≤ r ∧ r ≤ W.upper c then z else 0

def real : Window d := ⟨fun c => W.start c, fun c => W.lower c, fun c => W.upper c⟩

theorem active_eq : W.active C r = W.real.eligible C r := by simp [active,real,Window.eligible]

theorem charge_eq : (W.charge C r:ℝ) = W.real.charge C r := by
  simp [charge, real, Window.charge,Set.indicator,index]
  apply sum_congr rfl
  intro c _
  split <;> simp

theorem fee_eq (z : ℕ) (c : Fin d) :
    (W.fee r z c:ℝ) = W.real.weight r z c := by
  simp [fee,real,Window.weight]

theorem charge_work :
    Work (fun _ => False) (1+d*(2+(d+1)+1+1)) (W.charge C r) := by
  have hc : C.card ≤ d := by simpa using card_le_univ C
  refine (Work.sum C _ (a := 2+(d+1)+1) ?_).mono (by gcongr)
  intro c _
  split
  · apply Work.one.div
    have hh : (C.filter (fun j => W.start j ≤ W.start c)).card ≤ d :=
      (card_filter_le _ _).trans hc
    exact (Work.nat _).mono (Nat.succ_le_succ hh)
  exact (show Work (fun _ => False) 1 0 by simpa using Work.nat (I := fun _ => False) 0).mono
    (by omega)

end QWindow

local notation "V" => Fin (P.rank+1)

def low (i c : V) := x (.inl (c,i)) - x (.inr (.inr i))/2
def high (i c : V) := x (.inl (c,i)) + x (.inr (.inr i))/2
def site (i : V) : QWindow (P.rank+1) := ⟨low x i, low x i, high x i⟩

def edge (e : Fin P.ne) : QWindow (P.rank+1) :=
  ⟨fun c => min (low x (P.H.src e) c) (low x (P.H.dst e) c),
    fun c => min (high x (P.H.src e) c) (high x (P.H.dst e) c),
    fun c => max (low x (P.H.src e) c) (low x (P.H.dst e) c)⟩

theorem low_eq (i c : V) : (low x i c:ℝ) = (vectorMetric P x).low i c := by
  simp [low, Metric.low,vectorMetric,unpack]

theorem high_eq (i c : V) : (high x i c:ℝ) = (vectorMetric P x).high i c := by
  simp [high, Metric.high,vectorMetric,unpack]

theorem site_eq (i : V) : (site x i).real = (vectorMetric P x).siteWindow i := by
  simp [site,QWindow.real,low_eq,high_eq,Metric.siteWindow]

theorem edge_eq (e : Fin P.ne) : (edge x e).real = (vectorMetric P x).edgeWindow e := by
  simp [edge,QWindow.real,low_eq,high_eq,Metric.edgeWindow]

end ThinTrees.Site.Demand.Rounding
