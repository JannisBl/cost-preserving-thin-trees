module

public import ThinTrees.FormSeriesBound
public import ThinTrees.FramePrecision

@[expose] public section

/-! # Integer scheduling and rational matrix history for one attempt -/

namespace ThinTrees.Refined
open Form Form.Taylor Matrix Finset
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

/-- The ceiling in the paper is an integer in this normalization. -/
def ticks (n t e : ℕ) := 16 * (n * (e+1)) * (inverseRate n t)^2

def orders (n t T : ℕ) :=
  (range (degree (n+t)+1)).filter fun a =>
    0 < a ∧ 3*T ≤ a * inverseRate n t ∧ 32 * inverseRate n t ≤ 2^a

def firstOrder (n t T : ℕ) :=
  if h : (orders n t T).Nonempty then (orders n t T).min' h else 0

theorem time_eq (P : Pool T) : ticks n t (Fintype.card P.Edge) = rounds P := by
  rw [rounds,inverseRate_eq,inv_pow,div_inv_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_option]
  unfold ticks
  symm
  convert Nat.ceil_natCast (R := ℝ) (16*(n*(Fintype.card P.Edge+1))*(inverseRate n t)^2)
    using 2
  push_cast
  rfl

theorem qualifies (P : Pool T) (a : ℕ) :
    a ∈ orders n t (rounds P) ↔ a ≤ degree (n+t) ∧
      Sufficient (margin n / budget T / 4 * rounds P) (margin n / budget T) a := by
  have hi : (0:ℝ) < inverseRate n t := by unfold inverseRate; positivity
  rw [orders,mem_filter,mem_range,Nat.lt_succ_iff,Sufficient,inverseRate_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · have he : 12*((inverseRate n t:ℝ)⁻¹/4 * rounds P) = 3 * rounds P / inverseRate n t := by
      field_simp; ring
    rw [he,div_le_iff₀ hi]
    norm_cast
  · have he : (inverseRate n t:ℝ)⁻¹ / 32 = 1 / (32 * inverseRate n t) := by field_simp
    rw [he,one_div,inv_pow,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,one_mul]
    norm_cast

theorem first_spec (P : Pool T) :
    let T₀ := rounds P
    let a := firstOrder n t T₀
    let s := margin n / budget T
    a ≤ degree (n+t) ∧ Sufficient (s/4*T₀) s a ∧
    ∀ k, Sufficient (s/4*T₀) s k → a ≤ k := by
  have hpos : 0 < margin n / budget T := div_pos (by unfold margin; positivity) (budget_pos _)
  obtain ⟨a,ha,hm⟩ := least_terms (margin n/budget T/4 * rounds P) hpos
  have h : a ∈ orders n t (rounds P) :=
    (qualifies P a).mpr ⟨least_le P (by omega) (by omega) hm,ha⟩
  have hu : (orders n t (rounds P)).Nonempty := ⟨_,h⟩
  simp only [firstOrder,dite_eq_left hu]
  have hs := (qualifies P _).mp (min'_mem _ hu)
  exact ⟨hs.1,hs.2,fun k hk => (min'_le _ _ h).trans (hm k hk)⟩

noncomputable section
variable (P : Pool T)

abbrev Index := Fin n × Option P.Edge
abbrev Panel := Option P.Edge → Matrix (Fin n) (Fin n) ℚ

structure Row where
  form : Matrix (Fin n) (Fin n) ℚ
  penalty : P.Edge → ℚ

def Row.real {P : Pool T} (r : Row P) := r.form.map (fun a => (a:ℝ))
def Row.cost {P : Pool T} (r : Row P) : P.Edge → ℝ := fun e => r.penalty e

def Row.blocks {P : Pool T} (r : Row P) : Panel P
  | none => r.form
  | some e =>
    let v := Frame.edge G ℚ (P.label e)
    r.form - ((up t 1 12:ℚ) * (1 - r.penalty e)) • vecMulVec v v

abbrev History := ℕ → Row P

def boundQ (n t : ℕ) : ℚ := ((100 * (1 + (n+1) + t*n) : ℕ):ℚ)^12

def shifted (H : History P) (j : ℕ) :=
  let ρ := (inverseRate n t:ℚ)⁻¹
  let N := ticks n t (Fintype.card P.Edge)
  (-(ρ/4/boundQ n t)) • (∑ k ∈ range j, blockDiagonal (H k).blocks) +
    (ρ/4*N) • (1 : Matrix (Index P) (Index P) ℚ)

def panel (H : History P) (j : ℕ) : Panel P :=
  let N := ticks n t (Fintype.card P.Edge)
  (reduced (shifted P H j) (firstOrder n t N)).blockDiag

theorem boundQ_eq (T : Pack G x t) : (boundQ n t:ℝ) = budget T := by
  simp only [boundQ,budget,size_trees]
  push_cast
  rfl

theorem blocks_eq (r : Row P) (i l : Index P) :
    ((blockDiagonal r.blocks i l:ℚ):ℝ) =
      response (record P) (gamma t) r.real r.cost i l := by
  rw [response,Matrix.blockDiagonal_apply,Matrix.blockDiagonal_apply]
  split
  · cases i.2 <;>
      simp [Row.blocks,block,Row.real,Row.cost,record,edgeForm,Matrix.sub_apply,
        Matrix.smul_apply,vecMulVec_apply,Frame.cast_edge,(power_parameters t).1]
  simp

def past (H : History P) (j : ℕ) :=
  state (fun k => response (record P) (gamma t) (H k).real (H k).cost)
    (margin n / budget T / 4) (budget T) j

theorem shifted_eq (H : History P) (j : ℕ) :
    Represents (shifted P H j)
      (past P H j + (margin n / budget T / 4 * rounds P) • (1 : Big (Fin n) P.Edge)) := by
  intro i l
  simp only [shifted,past,state,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,Rat.cast_div,Rat.cast_inv,
    Rat.cast_sum,blocks_eq,boundQ_eq T,time_eq P,inverseRate_eq,Rat.cast_natCast]
  by_cases h : i = l <;> simp [Matrix.one_apply,h]

theorem panel_eq (H : History P) (j : ℕ) (e : Option P.Edge) (i l : Fin n) :
    (panel P H j e i l:ℝ) =
      normalized (queryMatrix P (firstOrder n t (rounds P)) j
        (fun k => (H k).real) (fun k => (H k).cost)) e i l := by
  rw [panel,time_eq P,Matrix.blockDiag_apply]
  exact reduced_spec (shifted_eq P H j) _ (i,e) (l,e)

end
end ThinTrees.Refined
