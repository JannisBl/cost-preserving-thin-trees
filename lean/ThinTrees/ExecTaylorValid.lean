module

public import ThinTrees.ExecTaylor
public import ThinTrees.RoundHistory

@[expose] public section

/-! # The Taylor guard on actual histories

Each term of the full series is block diagonal. The common
denominator and trace estimate of the manuscript therefore bound
all entries that the individual block machines must store. -/

noncomputable section
namespace ThinTrees.Runtime.Series
open Matrix Refined Form Form.Taylor
open Deletion.Metric (table)
open Optimization (Bits)

variable {K : Type} [Fintype K] [DecidableEq K] {n : ℕ}

lemma term_block (W : K → Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    term (blockDiagonal W) k = blockDiagonal (fun e => term (W e) k) := by
  induction k with
  | zero => exact (blockDiagonal_one (m := Fin n) (o := K) (α := ℚ)).symm
  | succ k ih =>
    rw [term,ih,← blockDiagonal_mul]
    ext ⟨i,e⟩ ⟨l,f⟩
    by_cases he : e = f
    · subst f
      simp only [of_apply,blockDiagonal_apply_eq,term]
    · simp only [of_apply,blockDiagonal_apply_ne _ _ _ he,zero_div]

lemma series_block (W : K → Matrix (Fin n) (Fin n) ℚ) (a : ℕ) :
    series (blockDiagonal W) a = blockDiagonal (fun e => series (W e) a) := by
  ext ⟨i,e⟩ ⟨l,f⟩
  by_cases he : e = f
  · subst f
    simp only [series,Matrix.sum_apply,term_block,blockDiagonal_apply_eq]
  simp [series,Matrix.sum_apply,term_block,blockDiagonal_apply_ne _ _ _ he]

variable {m t j : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T} {H : History P}

def block (H : History P) (j : ℕ) (e : Option P.Edge) : Matrix (Fin n) (Fin n) ℚ :=
  let ρ := (inverseRate n t:ℚ)⁻¹
  let N := ticks n t (Fintype.card P.Edge)
  (-(ρ/4/boundQ n t)) • (∑ k ∈ Finset.range j, (H k).blocks e) +
    (ρ/4*N) • (1 : Matrix (Fin n) (Fin n) ℚ)

lemma blocks (H : History P) (j : ℕ) :
    shifted P H j = blockDiagonal (block H j) := by
  ext ⟨i,e⟩ ⟨l,f⟩
  by_cases he : e = f
  · subst f
    simp [shifted,blockDiagonal_apply_eq,block,Matrix.sum_apply,Matrix.one_apply]
  simp [shifted,blockDiagonal_apply_ne _ _ _ he,Matrix.sum_apply,he]

lemma term_cap {a u : ℕ} (h : a ≤ degree (n+t)) (he : u ≤ (n+t)*(n+t)) :
    Taylor.bits (scale n t + (2*u)^2) (n*(u+1)) a ≤ testBits (n+t) := by
  have h₁ : n ≤ n+t := Nat.le_add_right _ _
  have h₂ : t ≤ n+t := Nat.le_add_left _ _
  unfold testBits dim Taylor.bits scale
  gcongr

set_option maxHeartbeats 400000 in
theorem term_bound (hj : j ≤ rounds P) (h : ValidHistory H j) (e : Option P.Edge) :
    ∀ k < firstOrder n t (rounds P), ∀ i l,
      Bits (testBits (n+t)) (term (block H j e) k i l) := by
  intro k hk i l
  let M := fun i => response (record P) (gamma t) (H i).real (H i).cost
  let D := denominator (Fintype.card P.Edge)
  have hD := denominator_pos (Fintype.card P.Edge)
  obtain ⟨hh,hr⟩ := state_spec hj h
  obtain ⟨h₁,h₂⟩ := scale_clears T (rounds P)
  have hm : Form.OnGrid D (∑ i ∈ Finset.range j, M i) :=
    Form.OnGrid.sum (fun i hi => (h i (Finset.mem_range.mp hi)).1.grid_response
      (fun e => pair_integral (G.src (P.label e)) (G.dst (P.label e))) (Form.Clears.nat _ _))
  have hg : Form.OnGrid (scale n t*D) (past P H j +
      (margin n/budget T/4 * rounds P) • (1 : Big (Fin n) P.Edge)) :=
    Form.OnGrid.add (fun i l => h₁.mul (hm i l))
      ((Form.OnGrid.one 1).smul (h₂.enlarge (dvd_mul_right _ _)))
  have hd : 0 < scale n t*D := Nat.mul_pos (by unfold scale; positivity) hD
  have hu : scale n t*D ≤ 2^(scale n t+(2*Fintype.card P.Edge)^2) := by
    rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (denominator_bound _)
  have hs := first_spec P
  have hb := bits_entry (term_spec (shifted_eq P H j) k)
    (term_height hh hr hs.2.1 hg hd hu hk) (i,e) (l,e)
  rw [blocks,term_block,blockDiagonal_apply_eq] at hb
  have he : Fintype.card P.Edge ≤ (n+t)*(n+t) := P.edge_count.trans (Nat.mul_le_mul
    (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have ha := hs.1
  apply Bits.mono hb
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  exact term_cap ha he

theorem sum_block (hj : j ≤ rounds P) (h : ValidHistory H j) (e : Option P.Edge) :
    sum (n,testBits (n+t),table (block H j e)) (firstOrder n t (rounds P)) =
      table (series (block H j e) (firstOrder n t (rounds P))) :=
  sum_eq _ (term_bound hj h e)

end ThinTrees.Runtime.Series
