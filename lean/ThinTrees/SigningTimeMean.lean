module

public import ThinTrees.RoundHistory
public import ThinTrees.FormWidth

@[expose] public section

/-! # Read out the exact average and retained records of a completed run -/

noncomputable section
namespace ThinTrees.Refined
open Matrix Form Finset Frame.Elimination

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} (H : History P)

def exactMean : Matrix (Fin n) (Fin n) ℚ :=
  let j := ticks n t (Fintype.card P.Edge)
  (j:ℚ)⁻¹ • ∑ i ∈ range j, (H i).form

def retained : Finset P.Edge :=
  let j := ticks n t (Fintype.card P.Edge)
  univ.filter fun e => (j:ℚ)⁻¹ * (∑ i ∈ range j, (H i).penalty e) ≤ 1/2

theorem exactMean_eq : castM (exactMean H) = mean (rounds P) (fun i => (H i).real) := by
  ext a b
  simp only [exactMean,time_eq,castM,mean,Row.real,map_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast]

theorem retained_eq : retained H =
    univ.filter (fun e => deficit (rounds P) (fun i => (H i).cost) e ≤ 1/2) := by
  apply Finset.ext
  intro e
  simp only [retained,time_eq,mem_filter,mem_univ,true_and]
  unfold deficit Row.cost
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem readout (hn : 0 < n) (hv : ValidHistory H (rounds P)) :
    let Y := castM (exactMean H)
    Height (width (n+t)) Y ∧ Y.PosSemidef ∧
    (∀ s, ground s ⬝ᵥ Y *ᵥ ground s ≤ 22*T.load s) ∧
    (∀ e ∈ retained H, (Y - ((gamma t:ℝ)/2) • record P e).PosSemidef) ∧
    ∀ i, (((P.group i) \ retained H).card:ℝ) ≤ 2 * (allowance t:ℝ) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hr := budget_pos T
  have hρ : 0 < margin n / budget T := by unfold margin; positivity
  have h₀ : 0 < rounds P := by unfold rounds; apply Nat.ceil_pos.mpr; positivity
  have hsize : 16 * (Fintype.card (Fin n × Option P.Edge) : ℝ) ≤
      rounds P * (margin n / budget T)^2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  obtain ⟨Y,keep,rfl,rfl,_,hy,hc,hd,hbad⟩ := auxiliary (B := allowance t)
    (γ := gamma t) (record_psd P) (Nat.cast_nonneg _) hρ hr hsize
    (fun j => (H j).real) (fun j => (H j).cost) P.group ground T.load
    (fun j hj => (hv j hj).1.grid.rational (denominator_pos _))
    (fun j hj => (hv j hj).1.symmetric) (fun j hj => (hv j hj).1.nonneg)
    (fun j hj => (hv j hj).1.budget) (fun j hj => (hv j hj).1.cut)
    (fun j hj => (hv j hj).1.norm_bound) (fun j hj => (hv j hj).2)
  rw [exactMean_eq,retained_eq]
  exact ⟨mean_height P h₀ (fun j hj => (hv j hj).1.grid) hy hc,hy,hc,hd,hbad⟩

end ThinTrees.Refined
