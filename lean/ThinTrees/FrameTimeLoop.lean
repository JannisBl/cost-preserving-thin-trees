module

public import ThinTrees.FrameTime

@[expose] public section

/-! # A rational determinant transcript for the frame rescaling loop

Each round computes the current determinant once and one determinant
per possible update. The trace includes the final unsuccessful round
if the leverage test terminates before the fuel is exhausted.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset Elimination
variable {n m b r k : ℕ} {G : Graph (n+1) m} {q : Weights m}

lemma Sized.clear {x : ℚ} (hx : Sized k x) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^k ∧ Form.Clears d (x:ℝ) ∧ |(x:ℝ)| ≤ (2:ℝ)^k := by
  obtain ⟨p,a,ha,hp,ha',rfl⟩ := hx
  have hn : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have he : (a.natAbs:ℝ) = |(a:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hv : |(p:ℝ)| ≤ (2:ℝ)^k := by
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs] at hp
    exact_mod_cast hp
  have h1 : 1 ≤ |(a:ℝ)| := by rw [← he]; exact_mod_cast (show 1 ≤ a.natAbs by omega)
  refine ⟨a.natAbs,by omega,ha',?_,?_⟩
  · unfold Form.Clears
    rw [he,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨-p, by rw [abs_of_neg h]; push_cast; field_simp⟩
    exact ⟨p, by rw [abs_of_pos h]; field_simp⟩
  push_cast
  rw [abs_div]
  exact (div_le_self (abs_nonneg _) h1).trans hv

def commonBits (n k : ℕ) := k*(n*n) + k

theorem height_of_entries {A : Matrix (Fin n) (Fin n) ℚ} (ha : ∀ i j, Sized k (A i j)) :
    Form.Height (commonBits n k) (castM A) := by
  choose d hd hb hc hv using fun t : Fin n × Fin n => (ha t.1 t.2).clear
  let D := ∏ t, d t
  have hD : D ≤ 2^(k*(n*n)) := by
    rw [pow_mul]
    simpa using Finset.prod_le_prod (s := univ) (fun i _ => hb i)
  refine ⟨D,Finset.prod_pos fun i _ => hd i,hD.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),?_,?_⟩
  · intro i j
    exact (hc (i,j)).enlarge (dvd_prod_of_mem _ (mem_univ _))
  · intro i j
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg D),commonBits,pow_add]
    exact mul_le_mul (by exact_mod_cast hD) (hv (i,j)) (abs_nonneg _) (by positivity)

theorem det_size {A : Matrix (Fin n) (Fin n) ℚ} (ha : Form.Height k (castM A)) :
    Sized (Form.minorBits n k) A.det := by
  obtain ⟨d,hd,hb,hg,hv⟩ := ha
  obtain ⟨p,he,hp⟩ := hg.det_bound hv
  rw [Fintype.card_fin] at he hp
  refine Sized.cast (q := (d:ℤ)^n) (by positivity) hp ?_ ?_
  · rw [Int.natAbs_pow,Int.natAbs_natCast,Form.minorBits,pow_add,pow_mul 2 k]
    exact (Nat.pow_le_pow_left hb n).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [Rat.cast_det,eq_div_iff (by positivity),mul_comm]
    push_cast
    exact he

def matrixBits (n m k : ℕ) := commonBits n (m*(k+1+1+1))

theorem rationalS_size (G : Graph (n+1) m) (h : ∀ e, Sized k (q e)) :
    Form.Height (matrixBits n m k) (castM (rationalS G q)) := by
  apply height_of_entries
  intro i j
  simp only [rationalS,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,← mul_assoc]
  exact Sized.total fun e => ((h e).mul (edge_size G e i)).mul (edge_size G e j)

def factorBits (b : ℕ) := 4+b+b+1

theorem change_size (h : ∀ e, Sized k (q e)) (e f : Fin m) :
    Sized (factorBits b + k) (change b q e f) := by
  by_cases hf : f = e
  · rw [hf,change,Function.update_self]
    have hc : Sized (4+b+b) (cQ b) := by
      rw [cQ,one_div,sq,← mul_assoc]
      exact (((Sized.nat 4).mul (Sized.nat b)).mul (Sized.nat b)).inv
    have hd : Sized (factorBits b) (1 - cQ b) := by
      simpa only [zero_add,sub_eq_add_neg,factorBits] using (Sized.one 0).add hc.neg
    exact hd.mul (h e)
  rw [change,Function.update_of_ne hf]
  exact (h f).mono (Nat.le_add_left _ _)

/-- List of weight vectors on which a batch of determinant tests is made. -/
def batches (G : Graph (n+1) m) (b : ℕ) : ℕ → Weights m → List (Weights m)
  | 0, _ => []
  | j+1, q => q :: if h : (bad G b q).Nonempty then
      batches G b j (change b q ((bad G b q).min' h)) else []

theorem batches_spec (G : Graph (n+1) m) (b j : ℕ) (h : ∀ e, Sized k (q e)) :
    (batches G b j q).length ≤ j ∧
    (∀ e, Sized (j*factorBits b+k) (run G b j q e)) ∧
    ∀ w ∈ batches G b j q, ∀ e,
      Sized (j*factorBits b+k) (w e) ∧
      ∀ f, Sized (j*factorBits b+k) (change b w f e) := by
  induction j generalizing k q with
  | zero => simpa [batches,run] using h
  | succ j ih =>
    rw [batches,run,Nat.succ_mul,add_assoc]
    by_cases hh : (bad G b q).Nonempty
    · simp only [dite_eq_left hh,List.length_cons,List.mem_cons]
      let e := (bad G b q).min' hh
      obtain ⟨hl,hw,ht⟩ := ih (change_size (b := b) h e)
      refine ⟨Nat.succ_le_succ hl,hw,fun w h' => ?_⟩
      rcases h' with rfl|h'
      · exact fun f => ⟨(h f).mono (by omega),fun i => (change_size h i f).mono (by omega)⟩
      exact ht _ h'
    simp only [dite_eq_right hh,List.length_cons,List.length_nil,List.mem_singleton]
    exact ⟨by omega,fun f => (h f).mono (by omega),fun w hw f => by
      subst w
      exact ⟨(h f).mono (by omega),fun i => (change_size h i f).mono (by omega)⟩⟩

def fuel (m b : ℕ) := 8*b^4*m
def weightBits (m b : ℕ) := fuel m b * factorBits b
def dataBits (n m b : ℕ) := matrixBits n m (weightBits m b)

theorem frame_cost (G : Graph (n+1) m) (b : ℕ) :
    let rounds := batches G b (fuel m b) 1
    rounds.length * (m+1) ≤ fuel m b * (m+1) ∧
    (∀ w ∈ rounds,
      Sized (Form.minorBits n (dataBits n m b)) (detQ G w) ∧
      ∀ e, Sized (Form.minorBits n (dataBits n m b)) (detQ G (change b w e))) ∧
    (∀ e, Sized (weightBits m b) (weights G b e)) ∧
    Form.Height (dataBits n m b) (castM (rationalS G (weights G b))) := by
  have hs := batches_spec (q := 1) G b (fuel m b) (fun _ => Sized.one 0)
  simp only [add_zero] at hs
  obtain ⟨hl,hw,ht⟩ := hs
  refine ⟨Nat.mul_le_mul_right _ hl,fun w h => ?_,hw,rationalS_size G hw⟩
  exact ⟨det_size (rationalS_size G (fun i => (ht w h i).1)),
    fun e => det_size (rationalS_size G (fun i => (ht w h i).2 e))⟩

end ThinTrees.Frame
