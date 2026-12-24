module

public import ThinTrees.SiteInitial
public import ThinTrees.SigningTimeMembership

@[expose] public section

/-! # Terminal factors of the rational packing average

At a leaf the t-scaled rank inequalities already imply sparsity, so
all copies can be retained. The ordering for the records uses the
prefix sums of their multiplicities. No choice of trees is needed.
-/

noncomputable section
namespace ThinTrees.Site
open Decomposition Marginal Finset

variable {n m d t : ℕ} {G : Graph (n+1) m} {H : Graph d m}
  {B : Bags n d} {z : QVector m}

structure Numbered (t : ℕ) (G : Graph (n+1) m) (B : Bags n d) (H : Graph d m)
    (x : EdgeVec m) where
  family : InitialFamily t G B H x
  count : ℕ
  index : Fin count ≃ family.Q

def copiesAt (t : ℕ) (z : QVector m) (i : Fin m) := ⌊(t:ℚ)*z i⌋₊

theorem scaled_count (h : Source t G B H (real z)) (e : Fin m) :
    (t:ℝ) * real z e = copiesAt t z e := by
  obtain ⟨a,ha⟩ := h.whole e
  have hh : (t:ℚ)*z e = a := by unfold real at ha; exact_mod_cast ha
  rw [ha,copiesAt,hh,Nat.floor_natCast]

def terminalRecords (h : Source t G B H (real z)) (hd : 2 ≤ d)
    (hterm : ¬ ∃ Y, Tight H (real z) Y) :
    Numbered t G B H (real z) := by
  cases d with
  | zero => omega
  | succ d =>
    let b := copiesAt t z
    have hb (e : Fin m) : (t:ℝ) * real z e = b e := scaled_count h e
    let E := Σ e, Fin (b e)
    let g : Fin (∑ i, b i) ≃ E := finSigmaFinEquiv.symm
    let tag := fun i ↦ (g i).1
    let J : Graph (d+1) (∑ i, b i) := ⟨H.src ∘ tag,H.dst ∘ tag⟩
    have htag (i) : 0 < real z (tag i) := by
      have hpos : 0 < b (tag i) := Nat.zero_lt_of_lt (g i).2.isLt
      have ht : 0 < (t:ℝ) * real z (tag i) := by rw [hb]; exact_mod_cast hpos
      exact pos_of_mul_pos_right ht (Nat.cast_nonneg _)
    have heq (w : EdgeVec m) : ∑ i, w (tag i) = ∑ e, (t * real z e) * w e := by
      rw [show ∑ i, w (tag i) = ∑ i : E, w i.1 from g.sum_comp (fun i ↦ w i.1),
        Fintype.sum_sigma]
      simp [hb]
    have hmass (S : Finset (Fin m)) :
        (∑ i, incidence S (tag i)) = (t:ℝ) * ∑ e ∈ S, real z e := by
      rw [heq]
      conv_rhs => rw [← cost_indicator,cost,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    let P : Site n m := ⟨d,∑ i,b i,J,tag,B.bag,by omega,B.nonempty,B.disjoint,
      fun i => h.proper (by omega) _ (htag i)⟩
    have hs : P.Sparse t := by
      intro W
      by_cases hw : W.Nonempty
      · have hsize : 1 ≤ W.card := card_pos.mpr hw
        have hw' : ((J.inside W).card:ℝ) = (t:ℝ)*∑ e ∈ H.inside W, real z e := by
          rw [← hmass]
          simp only [incidence,Graph.mem_inside,sum_boole]
          rfl
        have hh := hw'.le.trans (mul_le_mul_of_nonneg_left
          (Graph.poly_rank (by omega) h.poly W hw) (Nat.cast_nonneg t))
        change (J.inside W).card ≤ _
        exact_mod_cast hh
      rw [not_nonempty_iff_eq_empty.mp hw]
      simp [Graph.inside]
    have hq : P.Strength t := by
      intro k p hp
      have he := hmass (H.crossing p)
      have he' : ∑ i, incidence (H.crossing p) (tag i) =
          ((J.crossing p).card : ℝ) := by
        simp only [incidence,Graph.mem_crossing,sum_boole]
        rfl
      rw [he'] at he
      exact (mul_le_mul_of_nonneg_left (H.partition_poly h.poly p hp) (by positivity)).trans he.ge
    refine ⟨⟨Unit,inferInstance,fun _ ↦ P,
      fun _ ↦ ⟨fun i => h.compatible _ (htag i),hs,hq⟩,?_,?_,?_,?_⟩,1,Equiv.ofUnique _ _⟩
    · simp [P]
    · intro _ f
      simp only [Fintype.sum_unique]
      rfl
    · intro _ w hw
      simp only [Fintype.sum_unique]
      exact (heq w).le
    intro _ U hU
    let A := U ()
    have ha : A ∈ J.trees := hU ()
    have hcon : H.Connects (A.image tag) := by
      intro s hs
      obtain ⟨i,hi,hcross⟩ := ha.1 s hs
      exact ⟨tag i,mem_image_of_mem tag hi,hcross⟩
    have he : (A.image tag).card = A.card := le_antisymm card_image_le (by
      rw [Frame.tree_card J ha]
      exact Frame.connected_card H hcon)
    have ht := Frame.tree_of_connected H hcon (he.trans (Frame.tree_card J ha))
    refine ⟨A.image tag,terminal_extends (rank_of_packing treePacking) (by omega) h.poly
      hterm (H.tree_mem_poly ht) ?_,?_⟩
    · intro e he'
      refine ite_eq_right fun ha ↦ ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (htag i).ne' he'
    intro w _
    rw [sum_image (card_image_iff.mp he)]
    simp only [Fintype.sum_unique]
    exact le_rfl

end ThinTrees.Site
