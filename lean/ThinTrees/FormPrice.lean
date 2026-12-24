module

public import ThinTrees.FormNorm
public import ThinTrees.Tests
public import ThinTrees.MarkedIntegral

@[expose] public section

/-! # Record prices, deficits and one class of separated centers -/

noncomputable section
namespace ThinTrees.Form

open Matrix Finset
open scoped MatrixOrder
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

abbrev Blocks (P : Pool T) := Option P.Edge → Mat n

theorem test_total {P : Pool T} {Q : Blocks P} (hQ : Test Q) :
    (totalTest Q).PosSemidef ∧ (totalTest Q).trace = 1 := by
  refine ⟨nonneg_iff_posSemidef.mp (sum_nonneg fun i _ => (hQ.psd i).nonneg),?_⟩
  rw [totalTest,trace_sum,hQ.unit]

theorem price_nn {P : Pool T} {Q : Blocks P} (hQ : Test Q) (e : P.Edge) :
    0 ≤ price (record P) (gamma t) Q e :=
  mul_nonneg (Nat.cast_nonneg _) (trace_product_nonneg (hQ.psd _) (record_psd P e))

theorem price_sum_le {P : Pool T} {Q : Blocks P} (hQ : Test Q) :
    (∑ e, price (record P) (gamma t) Q e) ≤ 2 * (gamma t : ℝ) * size T := by
  have he (e : P.Edge) : price (record P) (gamma t) Q e ≤ 2 * (gamma t : ℝ) := by
    have hs : (Q (some e)).trace ≤ 1 := hQ.unit ▸
      single_le_sum (f := fun i => (Q i).trace) (fun i _ => (hQ.psd i).trace_nonneg)
        (mem_univ (some e))
    rw [price,mul_comm (2:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (dist₀_le (hQ.psd _) (G.src (P.label e)) (G.dst (P.label e))).trans (by linarith)
  refine (sum_le_sum (s := univ) fun e _ => he e).trans ?_
  have hcard : (Fintype.card P.Edge : ℝ) ≤ size T := by
    simpa [size] using P.subset (fun _ => 1) (fun _ => by norm_num)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hcard (by positivity)

variable (P : Pool T)

def highest (w : P.Edge → ℝ) (f : Fin P.q) :=
  if h : (P.group f).Nonempty then (P.group f).sup' h w else 0

def Hstar (w : P.Edge → ℝ) := ∑ f, highest P w f

theorem highest_nn {w : P.Edge → ℝ} (hw : ∀ e, 0 ≤ w e) (f : Fin P.q) :
    0 ≤ highest P w f := by
  unfold highest
  split
  · rename_i h
    obtain ⟨e,he,heq⟩ := exists_mem_eq_sup' h w
    rw [heq]
    exact hw e
  · exact le_rfl

theorem Hstar_nn {w : P.Edge → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ Hstar P w := sum_nonneg fun f _ => highest_nn P hw f

theorem le_highest (w : P.Edge → ℝ) (e : P.Edge) : w e ≤ highest P w e.1 := by
  have he : e ∈ P.group e.1 := by simp [Pool.group]
  rw [highest,dite_eq_left (show (P.group e.1).Nonempty from ⟨e,he⟩)]
  exact le_sup' w he

/-- Allocate the entire exceptional budget at one maximizer, also when
two distinct marked endpoints have the same price. -/
theorem choose_deficit (w : P.Edge → ℝ) {B : ℝ} (hb : 0 ≤ B) :
    ∃ p : P.Edge → ℝ, (∀ e, p e = 0 ∨ p e = B) ∧ (∀ e, 0 ≤ p e) ∧ (∀ e, p e ≤ B) ∧
      (∀ f, ∑ e ∈ P.group f, p e ≤ B) ∧ ∑ e, p e * w e = B * Hstar P w := by
  have hlocal (f : Fin P.q) : ∃ p : P.Edge → ℝ, (∀ e, p e = 0 ∨ p e = B) ∧ (∀ e, 0 ≤ p e) ∧
      (∀ e, p e ≤ B) ∧ ∑ e ∈ P.group f, p e ≤ B ∧
        ∑ e ∈ P.group f, p e * w e = B * highest P w f := by
    unfold highest
    split
    · rename_i h
      obtain ⟨e,he,heq⟩ := exists_mem_eq_sup' h w
      refine ⟨fun i => if e = i then B else 0, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
      · dsimp only; split <;> simp
      · dsimp only; split <;> simp [hb]
      · dsimp only; split <;> simp [hb]
      · simp [he]
      · simp [ite_mul,he,heq]
    · exact ⟨0,fun _ => Or.inl rfl,fun _ => le_rfl,fun _ => hb,by simpa using hb,by simp⟩
  choose p hr h0 hB hg hp using hlocal
  refine ⟨fun e => p e.1 e,fun e => hr _ e,fun e => h0 _ e,fun e => hB _ e,fun f => ?_,?_⟩
  · refine le_trans (le_of_eq ?_) (hg f)
    exact sum_congr rfl fun e he => by dsimp only; rw [(mem_filter.mp he).2]
  rw [Hstar,Finset.mul_sum,← sum_fiberwise univ (fun e : P.Edge => e.1)]
  refine sum_congr rfl fun f _ => Eq.trans ?_ (hp f)
  exact sum_congr rfl fun e he => by dsimp only; rw [(mem_filter.mp he).2]

variable {I : Type} [Fintype I]
abbrev Marks (P : Pool T) (I : Type) := Marked.Instance I (Fin P.q) (Vertex n)

theorem W_bound (M : Marks P I) {w : P.Edge → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hcost : ∀ i, M.r i ≤ highest P w (M.color i)) : M.W ≤ Hstar P w := by
  refine sum_le_sum fun f _ => ?_
  unfold Marked.Instance.maximum
  split
  · exact sup'_le _ _ fun i hi => (hcost i).trans_eq
      (congrArg (highest P w) (mem_filter.mp hi).2)
  · exact highest_nn P hw f

theorem marks_card (M : Marks P I) (hm : P.Marks M) :
    Fintype.card I ≤ 2 * Fintype.card P.Edge := by
  obtain ⟨r,_,hr,_⟩ := hm
  have h := sum_le_sum (s := univ) fun e _ => hr e
  have he : ∑ e, (univ.filter (fun i => r i = e)).card = Fintype.card I := by
    simpa using sum_fiberwise univ r (fun _ => (1 : ℕ))
  rw [he] at h
  simpa [mul_comm] using h

abbrev Copies (T : Pack G x t) := Σ e, Fin (T.usage e)

def makeCopies (M : Marks P I) (ha : M.A = T.load) (hd : M.D = length T M.d) :
    M.Copies (Copies T) where
  src e := G.src e.1
  dst e := G.dst e.1
  cuts s := by
    simp [ha,Pack.load,Graph.cut,Fintype.sum_sigma,Marked.cut,Finset.sum_filter]
    refine sum_congr rfl fun e _ => ?_
    split <;> simp_all
  length := by simp [hd,length,Fintype.sum_sigma]

end ThinTrees.Form
