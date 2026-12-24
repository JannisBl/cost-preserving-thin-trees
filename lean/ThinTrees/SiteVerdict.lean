module

public import ThinTrees.ResponseTriangle
public import ThinTrees.FormTimeDemand

@[expose] public section

/-! # Inspect the actual deletion LP outputs before accepting a marked class -/

noncomputable section
namespace ThinTrees.Refined
open Form Site.Demand Finset
open scoped Classical

variable {n m t N : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T}

/-- A pass carries its proof. If rounding a violating solution does not
provide a valid split, the controller safely stops. -/
inductive Verdict (A : Refined T) (ok : Prop)
  | stop
  | split (w : Fault A)
  | pass (h : ok)

namespace Verdict
variable {g h : Prop}

def map (f : g → h) : Verdict A g → Verdict A h
  | stop => stop
  | split w => split w
  | pass p => pass (f p)

theorem map_ok (f : g → h) {r : Verdict A g} (hr : r ≠ stop) : r.map f ≠ stop := by
  cases r <;> simp_all [map]

variable {α : Type} {p : α → Prop} (visit : ∀ i, Verdict A (p i))

def inspect : (l : List α) → Verdict A (∀ i ∈ l, p i)
  | [] => pass (by simp)
  | i::l => match visit i with
    | stop => stop
    | split w => split w
    | pass hp => (inspect l).map (fun rest => List.forall_mem_cons.mpr ⟨hp,rest⟩)

theorem inspect_ok (hv : ∀ i, visit i ≠ stop) (l : List α) : inspect visit l ≠ stop := by
  induction l with
  | nil => simp [inspect]
  | cons i l ih =>
    rw [inspect]
    cases he : visit i with
    | stop => exact (hv _ he).elim
    | split w => simp
    | pass h => exact map_ok _ ih

def every {d : ℕ} {g : Fin d → Prop} (v : ∀ i, Verdict A (g i)) : Verdict A (∀ i, g i) :=
  (inspect v (List.finRange d)).map (fun h i => h i (List.mem_finRange _))

theorem every_ok {d : ℕ} {g : Fin d → Prop} {v : ∀ i, Verdict A (g i)}
    (hv : ∀ i, v i ≠ stop) : every v ≠ stop :=
  map_ok _ (inspect_ok v hv _)

end Verdict

structure Gate (t : ℕ) : Prop where
  pos : 0 < t
  large : 200*(tau t:ℝ) ≤ t
  saving : 4*(kappa t:ℝ)*Real.sqrt t ≤ tau t

def gate (t : ℕ) :=
  decide (0 < t ∧ 200 * up t 7 8 ≤ t ∧ (4 * up t 1 3)^2 * t ≤ (up t 7 8)^2)

theorem gate_iff (t : ℕ) : gate t = true ↔ Gate t := by
  have h : 4*(kappa t:ℝ)*Real.sqrt t ≤ tau t ↔ (4*kappa t)^2*t ≤ (tau t)^2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    norm_cast
  rw [gate,decide_eq_true_eq,(power_parameters t).2.2.1,(power_parameters t).2.2.2.1]
  exact ⟨fun p => ⟨p.1,by exact_mod_cast p.2.1,h.mpr p.2.2⟩,
    fun p => ⟨p.pos,by exact_mod_cast p.large,h.mp p.saving⟩⟩

theorem Gate.k_le (h : Gate t) : (kappa t:ℝ) ≤ 2 * Real.sqrt t := by
  rw [Real.sqrt_eq_rpow]
  exact (kappa_power h.pos).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.pos) (by norm_num)) (by norm_num))

theorem Gate.tau_le (h : Gate t) : (tau t:ℝ) ≤ t := by
  linarith [h.large,Nat.cast_nonneg (α:=ℝ) (tau t)]

variable (A : Refined T) (lp : Table.Solver) (h : Gate t)
  (i : Fin A.q) (M : Site.Demand (A.site i) N) (R : Site.Tails (A.site i) t)

theorem passed_scan (he : (scanLP lp M R (order (A.site i))).2 = none) (hN : 0 < N)
    (h : Gate t) : M.Certificate G t := by
  have hs := (scanLP_spec lp M R (order (A.site i))).2
  rw [he] at hs
  have hp : M.Passes R := fun D hd => hs D ((order_spec D).mpr hd)
  exact hp.certificate (A.ready i).compat hN h.k_le

def judge : Verdict A (0 < N → M.Certificate G t) := by
  by_cases hN : 0 < N
  · match he : (scanLP lp M R (order (A.site i))).2 with
    | none => exact .pass (fun _ => passed_scan A lp i M R he hN h)
    | some (D,y) =>
      let z := Rounding.refineLP M R D y hN
      if hu : checkShores (A.site i) t z.1 z.2 = true then
        exact .split ⟨i,z.1,z.2,(checkShores_spec _ _ _ _).mp hu⟩
      else exact .stop
  exact .pass (fun h => (hN h).elim)

theorem judge_ok (hs : SmallLoss t) : judge A lp h i M R ≠ .stop := by
  unfold judge
  split
  · rename_i hN
    split
    · simp
    rename_i D y he
    have hh := (scanLP_spec lp M R (order (A.site i))).2
    rw [he] at hh
    have ht := Rounding.refineLP_spec M R D y hN hs h.tau_le ((order_spec D).mp hh.1) hh.2
    simp only [dite_eq_left ((checkShores_spec _ _ _ _).mpr ht)]
    simp
  simp

end ThinTrees.Refined
