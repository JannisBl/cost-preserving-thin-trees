module

public import ThinTrees.DemandFixedOrder

@[expose] public section

/-! # From a failed rational metric test to the two actual shores

The orientation is fixed before the deletion scan. Once the solver gives
a violating vector, the remaining choices use finite comparisons of
rational or integral values.
-/

namespace ThinTrees.Site.Demand
namespace Rounding
open Finset

variable {n m N t : ℕ} {P : Site n m} (M : Demand P N) (A : Tails P t)
  (D : Deleted P) (x : Vector P) (r : ℚ) (π : Equiv.Perm (Fin (P.rank+1)))
local notation "V" => Fin (P.rank+1)

def colorOrder (d : ℕ) : List (Option (Fin d)) := none :: (List.finRange d).map some

theorem color_order (d : ℕ) : (colorOrder d).Nodup ∧ (colorOrder d).toFinset = univ := by
  constructor
  · rw [colorOrder,List.nodup_cons]
    exact ⟨by simp,(List.nodup_finRange d).map (Option.some_injective _)⟩
  ext i
  cases i <;> simp [colorOrder]

def colors (S : Finset (Fin N)) : Option V → Bool :=
  let C := M.centers A D
  let X := Dᶜ.filter fun i => omitted x C r π i
  let J := S \ M.touch A D X
  let c := fun i b => cluster x C r π (M.term A D i b)
  Paint.paint J (fun i => c i true) (fun i => c i false) (colorOrder _) (fun _ => false)

theorem colors_spec (S : Finset (Fin N)) :
    let L := vectorMetric P x
    let C := M.centers A D
    let J := S \ M.touch A D (L.newOmissions C D r π)
    let c := fun i b => L.cluster C r π (M.term A D i b)
    Paint.Run J (fun i => c i true) (fun i => c i false) univ (fun _ => false)
      (colors M A D x r π S) := by
  intro L C J c
  have h := Paint.paint_spec J (fun i => c i true) (fun i => c i false)
    (colorOrder _) (color_order _).1 (fun _ => false)
  rw [(color_order _).2] at h
  simpa only [colors,omitted_eq,cluster_eq,L,C,J,c,Metric.newOmissions] using h

def shore (C : Deleted P) (f : Option V → Bool) (b : Bool) :=
  univ.filter fun i => i ∉ D ∧ ¬ omitted x C r π i ∧ f (cluster x C r π i) = b

theorem shore_eq (C : Deleted P) (f : Option V → Bool) :
    shore D x r π C f = (vectorMetric P x).shore C D r π f := by
  funext b
  ext i
  simp [shore,Metric.shore,cluster_eq,omitted_eq]

def splitAt (S : Finset (Fin N)) : Deleted P × Deleted P :=
  let Y := shore D x r π (M.centers A D) (colors M A D x r π S)
  let b := decide ((Y true).card ≤ (Y false).card)
  (Y b,Y (!b))

theorem splitAt_spec (S : Finset (Fin N)) (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t)
    (hd : D.card ≤ 1) (hS : S.Nonempty)
    (hb : (vectorMetric P x).roundCost (M.centers A D) D r π t < loss t N S.card)
    (hsep : let L := vectorMetric P x
            let C := M.centers A D
            ∀ i ∈ S, ¬ L.omits C r π (M.term A D i true) →
              ¬ L.omits C r π (M.term A D i false) →
              L.cluster C r π (M.term A D i true) ≠ L.cluster C r π (M.term A D i false)) :
    let z := splitAt M A D x r π S
    P.Test t (tau t) z.1 z.2 := by
  simp only [splitAt,shore_eq]
  exact split_with hs ht hd hS hb hsep _ (colors_spec M A D x r π S)

def refineLP (hN : 0 < N) : Deleted P × Deleted P :=
  let C := M.centers A D
  let S := longer M A D x (threshold M A D x hN)
  let R := scale M A D x hN
  let r := radius x C D R t
  splitAt M A D x r (arrange x C D r t) S

theorem refineLP_spec (hN : 0 < N) (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t)
    (hd : D.card ≤ 1) (hw : Witness M A D x) :
    let z := refineLP M A D x hN
    P.Test t (tau t) z.1 z.2 := by
  let C := M.centers A D
  let S := longer M A D x (threshold M A D x hN)
  let R := scale M A D x hN
  let r := radius x C D R t
  let π := arrange x C D r t
  obtain ⟨hf,hn,hl⟩ := hw
  obtain ⟨hR,hS,hdist,hk⟩ := threshold_spec M A D x hN hn
  obtain ⟨_,hr,hb⟩ := radius_spec x C D R hN
    (centers_card (M := M) (A := A) (D := D)) hf hR hl
  refine splitAt_spec M A D x r π S hs ht hd hS ?_ ?_
  · refine ((round_bound x C D r t).trans_lt hb).trans_le ?_
    rw [div_le_iff₀ hR,loss]
    have hp := H_pos (show 0 < 2*N by omega)
    linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hp.le (factor_nonneg t N))]
  intro L C' i hi ha hb'
  exact hf.long_separated π hR hr (term_center i true) ha hb' (hdist i hi)

end Rounding

open Rounding Filter
variable {n m N t : ℕ} {P : Site n m} {G : Graph (n+1) m}

def check (lp : Table.Solver) (M : Demand P N) (A : Tails P t) (hN : 0 < N) :
    ℕ × Option (Deleted P × Deleted P) :=
  let z := scanLP lp M A (order P)
  (z.1,z.2.map fun y => refineLP M A y.1 y.2 hN)

theorem check_spec (lp : Table.Solver) (M : Demand P N) (A : Tails P t)
    (hc : P.Compatible G) (hN : 0 < N) (hs : SmallLoss t) (ht : (tau t:ℝ) ≤ t)
    (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t) :
    let z := check lp M A hN
    z.1 ≤ P.rank+2 ∧ match z.2 with
      | none => M.Passes A ∧ M.Certificate G t
      | some (U,W) => P.Test t (tau t) U W := by
  obtain ⟨hl,h⟩ := scanLP_spec lp M A (order P)
  refine ⟨by simpa [check,order] using hl,?_⟩
  simp only [check]
  cases he : (scanLP lp M A (order P)).2 with
  | none =>
    rw [he] at h
    have hpass : M.Passes A := fun D hd => h D ((order_spec D).mpr hd)
    exact ⟨hpass,hpass.certificate hc hN hk⟩
  | some z =>
    obtain ⟨D,x⟩ := z
    rw [he] at h
    exact refineLP_spec M A D x hN hs ht ((order_spec D).mp h.1) h.2

theorem deterministic_tests (solver : Table.Solver) : ∀ᶠ t : ℕ in atTop, AllTests t := by
  filter_upwards [small_loss,tau_small] with t hs ht
  intro n m P G hc hp
  obtain ⟨A⟩ := tails hp
  have hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact (kappa_power ht.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht.1) (by norm_num)) (by norm_num))
  have hτ : (tau t:ℝ) ≤ t := by linarith [ht.2,Nat.cast_nonneg (α:=ℝ) (tau t)]
  refine ⟨A,fun hN M => ?_⟩
  have h := (check_spec solver M A hc hN hs hτ hk).2
  cases he : (check solver M A hN).2 with
  | none => rw [he] at h; exact .inr h
  | some z =>
    obtain ⟨U,W⟩ := z
    rw [he] at h
    exact .inl ⟨U,W,h⟩

end ThinTrees.Site.Demand
