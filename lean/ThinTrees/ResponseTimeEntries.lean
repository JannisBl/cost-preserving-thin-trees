module

public import ThinTrees.ResponsePenalty

@[expose] public section

/-! # Arithmetic derivations for the response candidates

In a test round the rational panel is available. Recompute each
coefficient from its matched group size. The Laplacian can be summed
over its support, with at most tn nonzero terms regardless of the
number of zero labels in the ambient graph.
-/

noncomputable section
namespace ThinTrees.Refined
open Matrix Form Finset Optimization
open scoped Classical

variable {n m t b a : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Panel P}

def PanelBits (R : Panel P) (b : ℕ) := ∀ k i j, Bits b (R k i j)

def Panel.input (R : Panel P) := Prices.input (P := P) (fun k i j => R k i j)

theorem PanelBits.represents (h : PanelBits R b) :
    Prices.Represents (P := P) (fun k i j => R k i j) (asBlocks R) b :=
  fun _ _ _ => ⟨rfl,h _ _ _⟩

theorem panel_bits_of_height (h : ∀ k, Height b (asBlocks R k)) : PanelBits R b := by
  obtain ⟨V,hv⟩ := Prices.represent h
  intro k i j
  obtain ⟨he,hb⟩ := hv k i j
  change (V k i j:ℝ) = (R k i j:ℝ) at he
  exact (Rat.cast_injective he : V k i j = R k i j) ▸ hb

namespace Response
variable {I : ℚ → Prop}

def coefficient (N t : ℕ) := (t+1)+(N+1)+1
def matrix (N t : ℕ) := 1+N*((1+N*(coefficient N t+37))+1)
def chosen (n t : ℕ) := matrix (2*(t*n)) t
def lap (n t : ℕ) := 1+t*n*(t+14)
def total (n t b : ℕ) := 1+(t*n+1)*(b+2)
def trace (n a d : ℕ) := 1+n*((1+n*(a+d+2))+1)
def gain (n t b : ℕ) := trace n (total n t b) (chosen n t)
def metric (n t : ℕ) := lap n t + chosen n t + 1

theorem zero : Work I 1 0 := by simpa using (Work.nat (I := I) 0)

theorem pair_work (u v : Vertex n) (i j : Fin n) : Work I 11 (pairQ u v i j) :=
  (Prices.coord_work _ _ _).mul (Prices.coord_work _ _ _)

theorem tri_work (u v c d : Vertex n) (i j : Fin n) : Work I 35 (triQ u v c d i j) :=
  ((pair_work _ _ _ _).sub (pair_work _ _ _ _)).sub (pair_work _ _ _ _)

theorem factor_work {N : ℕ} : Work I (coefficient N t) (rationalFactor t N) := by
  have ht : up t 1 3 ≤ t := (power_limit (by decide) (by decide) _).1
  have hN : up N 1 2 ≤ N := (power_limit (by decide) (by decide) _).1
  exact ((Work.nat _).div (Work.nat _)).mono (by unfold coefficient; omega)

variable {Y : Mat n} {ε : ℝ} {w : P.Edge → ℝ}

theorem demand_work (F : Class P Y ε w) (i j : F.I) :
    Work I (coefficient (Fintype.card F.I) t) (demandQ F i j) := by
  have hc := card_le_univ (F.geom.selection.S (F.M.color i))
  simp only [demandQ]
  split
  · exact factor_work.mono (by unfold coefficient; omega)
  exact zero.mono (by unfold coefficient; omega)

theorem chosen_work (F : Class P Y ε w) (u v : Fin n) :
    Work I (chosen n t) (chosenQ F u v) := by
  have hc := (marks_card P F.M F.marks).trans (Nat.mul_le_mul_left _ P.edge_count)
  simp only [chosenQ,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine (Work.sum univ _ (fun i _ => Work.sum univ _ (fun j _ =>
    (demand_work F i j).mul (tri_work _ _ _ _ _ _)))).mono ?_
  simp only [card_univ,chosen,matrix,coefficient,Nat.add_assoc]
  gcongr

theorem edge_work (G : Graph (n+1) m) (e : Fin m) (u : Fin n) :
    Work I 5 (Frame.edge G ℚ e u) := by
  have he : Frame.edge G ℚ e u = Prices.coord (G.src e) (G.dst e) u := by
    apply Rat.cast_injective (α := ℝ)
    rw [Frame.cast_edge]
    simp [Prices.coord,Prices.unit_eq,Frame.edge]
  rw [he]
  exact Prices.coord_work _ _ _

theorem lap_work (T : Pack G x t) (u v : Fin n) :
    Work I (lap n t) (lapQ T u v) := by
  let S := univ.filter fun e => T.usage e ≠ 0
  have hs : S.card ≤ t*n := by
    have h : ∑ e, T.usage e = t*n := by
      have hh := size_trees T
      unfold Form.size at hh
      exact_mod_cast hh
    rw [← h]
    calc
      S.card = ∑ _e ∈ S, 1 := by simp
      _ ≤ ∑ e ∈ S, T.usage e := sum_le_sum fun _ he => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp he).2
      _ ≤ ∑ e, T.usage e := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have he (e : Fin m) : T.usage e ≤ t := by
    refine (sum_le_sum (s := univ) (g := fun _ : Fin t => 1)
      (fun i _ => show mark (T i).val e ≤ 1 by unfold mark; split <;> simp)).trans ?_
    simp
  have hq (e : Fin m) : Work I (t+1) (T.usage e:ℚ) := (Work.nat _).mono (Nat.add_le_add_right (he e) 1)
  simp only [lapQ,Frame.rationalS,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  rw [← sum_subset (subset_univ S) (by
    intro e _ hz
    have : T.usage e = 0 := by by_contra h; exact hz (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [this])]
  refine (Work.sum S _ (fun e _ => (hq e).mul ((edge_work G e u).mul (edge_work G e v)))).mono ?_
  unfold lap
  gcongr

theorem total_work (h : PanelBits R b) (u v : Fin n) :
    Work (Panel.input R) (total n t b) (totalQ R u v) := by
  simp only [totalQ,Matrix.sum_apply]
  refine (Work.sum univ _ (fun k _ => h.represents.read k u v)).mono ?_
  rw [card_univ,Fintype.card_option]
  have := P.edge_count
  unfold total
  gcongr

theorem trace_work {X Y : QMat n} {d : ℕ}
    (hx : ∀ i j, Work I a (X i j)) (hy : ∀ i j, Work I d (Y i j)) :
    Work I (trace n a d) (X*Y).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  refine (Work.sum univ _ (fun i _ => Work.sum univ _ (fun j _ =>
    (hx i j).mul (hy j i)))).mono ?_
  simp [trace,Nat.add_assoc]

theorem gain_work (h : PanelBits R b) {X : QMat n}
    (hx : ∀ i j, Work (Panel.input R) (chosen n t) (X i j)) :
    Work (Panel.input R) (gain n t b) (gainQ R X) :=
  trace_work (total_work h) hx

end Response
end ThinTrees.Refined
