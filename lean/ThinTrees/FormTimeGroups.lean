module

public import ThinTrees.FormTimeDyadic

@[expose] public section

/-! # Finding the exact dyadic majority radius

A majority intersects every subset of size at least half. In particular
a positive median has a witness at distance in (R/2,R]. Hence its
dyadic exponent is bounded by the height of the input distances. The
minimum dyadic threshold found by a finite scan recovers the value for
any choice of the top half, even in the presence of ties.
-/

namespace ThinTrees.Form.Prices.BinScan

open Finset Optimization Marked.Instance
variable {I : Type} {b : ℕ} {B : Finset I} {d : I → ℚ} {r : ℝ}

def count (B : Finset I) (d : I → ℚ) (x : ℚ) := (B.filter fun i => d i ≤ x).card

def major (B : Finset I) (d : I → ℚ) (x : ℚ) := B.card < 2 * count B d x

instance (B : Finset I) (d : I → ℚ) (x : ℚ) : Decidable (major B d x) :=
  inferInstanceAs (Decidable (_ < _))

def radii (b : ℕ) (B : Finset I) (d : I → ℚ) :=
  (indices b).filter fun j => major B d (power j)

def median (b : ℕ) (B : Finset I) (d : I → ℚ) :=
  if major B d 0 then 0 else
  if h : (radii b B d).Nonempty then power ((radii b B d).min' h) else 0

theorem common {x : ℚ} (hm : major B d x)
    (hf : B.card ≤ 2 * (B.filter fun i => r / 2 < (d i:ℝ)).card) :
    ∃ i ∈ B, r / 2 < (d i:ℝ) ∧ d i ≤ x := by
  classical
  let A := B.filter fun i => r / 2 < (d i:ℝ)
  let C := B.filter fun i => d i ≤ x
  have hU : (A ∪ C).card ≤ B.card := card_le_card
    (union_subset (filter_subset _ _) (filter_subset _ _))
  change B.card ≤ 2 * A.card at hf
  change B.card < 2 * C.card at hm
  have hc := card_union_add_card_inter A C
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A ∩ C).card by omega)
  obtain ⟨ha,hc⟩ := mem_inter.mp hi
  exact ⟨i,(mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hc).2⟩

theorem major_iff (x : ℚ) :
    major B d x ↔ B.card < 2 * (B.filter fun i => (d i:ℝ) ≤ (x:ℝ)).card := by
  simp [major,count]

theorem recover (h : Median B (fun i => (d i:ℝ)) r) (hd : ∀ i, Bits b (d i)) :
    (median b B d:ℝ) = r ∧ (r = 0 ∨ ∃ k ∈ indices b, r = rad k) := by
  rcases h with ⟨hm,rfl|⟨⟨k,rfl⟩,hf⟩⟩
  · have hz : major B d 0 := (major_iff _).mpr (by simpa using hm)
    simp [median,hz]
  have he : (power k:ℝ) = 2^k := power_eq _
  have hk : major B d (power k) := (major_iff _).mpr (by rw [he]; exact hm)
  have hh {a : ℚ} (ha : major B d a) : power k < 2*a := by
    obtain ⟨i,_,hi,hi'⟩ := common ha hf
    have h' : (d i : ℝ) ≤ a := by exact_mod_cast hi'
    exact_mod_cast (show (power k:ℝ) < 2*(a:ℝ) by rw [he]; linarith)
  have hz : ¬major B d 0 := by
    intro hz
    linarith only [power_pos k,hh hz]
  have hj : k ∈ indices b := by
    obtain ⟨i,_,ha,hb⟩ := common hk hf
    have hi : power k < 2*d i := by
      exact_mod_cast (show (power k:ℝ) < 2*(d i:ℝ) by rw [he]; linarith)
    obtain ⟨hl,hu⟩ := BinScan.range (hd i) (by linarith only [power_pos k,hi])
    have hlow := power_mono.le_iff_le.mp (hl.trans hb)
    have hhigh : k < (b:ℤ)+1 := power_mono.lt_iff_lt.mp (by rw [power_step]; linarith)
    exact mem_Icc.mpr ⟨hlow,by omega⟩
  have hx : k ∈ radii b B d := mem_filter.mpr ⟨hj,hk⟩
  have hn : (radii b B d).Nonempty := ⟨k,hx⟩
  have hmin := min'_le _ _ hx
  have hlt : k < (radii b B d).min' hn + 1 :=
    power_mono.lt_iff_lt.mp (by rw [power_step]; exact hh (mem_filter.mp (min'_mem _ hn)).2)
  rw [median,ite_eq_right hz,dite_eq_left hn,show (radii b B d).min' hn = k by omega]
  exact ⟨he,.inr ⟨k,hj,rfl⟩⟩

theorem median_work {J : ℚ → Prop} : Work J (5+4*b) (median b B d) := by
  have hz : Work J (5+4*b) 0 := by
    simpa using (Work.nat (I := J) 0).mono (show 0+1 ≤ 5+4*b by omega)
  unfold median
  split
  · exact hz
  split
  · rename_i hn
    exact power_work (mem_filter.mp (min'_mem _ hn)).1
  exact hz

end ThinTrees.Form.Prices.BinScan
