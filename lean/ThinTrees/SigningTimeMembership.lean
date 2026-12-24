module

public import ThinTrees.SigningTimeProposals
public import ThinTrees.ProductPrepare

@[expose] public section

/-! # Deciding membership before calling the face routine

If the input is nonnegative and has the correct total, a violating
nonempty set must be proper. Force one vertex in and one vertex out
by using the triple (a,a,c). This also catches loops on a singleton.
The min-cut reduction must hold before feasibility is known, so only
nonnegativity is used to justify the integer scaling.
-/

namespace ThinTrees.CostLP.IntegerCut
open Marginal Finset Closure

variable {n m : ℕ} {G : Graph n m} {x : QVector m}

theorem scaled_nonneg_eq (hx : ∀ e, 0 ≤ real x e) (i : Fin m) :
    (scale x : ℝ) * real x i = scaled x i := by
  have hq : ((x i).den:ℝ) * real x i = (x i).num := by
    unfold real
    exact_mod_cast (x i).den_mul_eq_num
  have hp : (0:ℝ) ≤ (x i).num := hq ▸ mul_nonneg (Nat.cast_nonneg _) (hx i)
  have hd : (x i).den ∣ scale x := dvd_prod_of_mem _ (mem_univ i)
  have hd' : ((scale x / (x i).den:ℕ):ℝ) * (x i).den = scale x :=
    by exact_mod_cast Nat.div_mul_cancel hd
  have habs : ((x i).num.natAbs:ℝ) = (x i).num := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_of_nonneg hp]
  rw [scaled,Nat.cast_mul,habs,← hq,← mul_assoc,hd']

theorem cost_nonneg_eq (hx : ∀ e, 0 ≤ real x e) (t : Closure.Triple n) (C : Cut n m) :
    (scale x:ℝ) * (triple G (real x) t.1 t.2.1 t.2.2).cost C = value (data G x t) C := by
  have he : (scale x:ℝ) * (triple G (real x) t.1 t.2.1 t.2.2).big = penalty n x := by
    simp only [Network.big,triple,penalty,one_mul,mul_add,mul_sum,mul_one,scaled_nonneg_eq hx,
      Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
  let H := triple G (real x) t.1 t.2.1 t.2.2
  have arc (i) : (data G x t i).1 = (H.arc i).1 ∧
      (data G x t i).2.1 = (H.arc i).2.1 ∧
      ((data G x t i).2.2:ℝ) = (scale x:ℝ) * (H.arc i).2.2 := by
    rcases i with ((e|v)|((e|e)|(v|v))) <;> refine ⟨rfl,rfl,?_⟩
    · exact (scaled_nonneg_eq hx e).symm
    · exact (mul_one _).symm
    · exact he.symm
    · exact he.symm
    · by_cases hv : v ∈ ({t.1,t.2.1} : Finset (Fin n))
      · simp only [data,H,Network.arc,triple,ite_eq_left hv]; exact he.symm
      simp only [data,H,Network.arc,triple,ite_eq_right hv,Nat.cast_zero,mul_zero]
    · by_cases hv : v ∈ ({t.2.2} : Finset (Fin n))
      · simp only [data,H,Network.arc,triple,ite_eq_left hv]; exact he.symm
      simp only [data,H,Network.arc,triple,ite_eq_right hv,Nat.cast_zero,mul_zero]
  change (scale x:ℝ) * H.cost C = _
  rw [Network.cost,mul_sum,value,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨ha,hb,hc⟩ := arc i
  rw [ha,hb,Nat.cast_ite,hc,Nat.cast_zero,mul_ite,mul_zero]

theorem minimum_nonneg (D : Solver) (hx : ∀ e, 0 ≤ real x e) (a c : Fin n) :
    (triple G (real x) a a c).Minimum (D.solve (data G x (a,a,c))) := by
  intro C
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale x by exact_mod_cast scale_pos x)
  rw [cost_nonneg_eq hx (a,a,c),cost_nonneg_eq hx (a,a,c)]
  exact_mod_cast D.minimum _ _

end ThinTrees.CostLP.IntegerCut

namespace ThinTrees.FaceAlgorithm
open Marginal Finset CostLP Closure

variable {n m : ℕ} (D : IntegerCut.Solver) (G : Graph n m) (z : QVector m)

def region (a c : Fin n) := (D.solve (IntegerCut.data G z (a,a,c))).1

def member : Bool :=
  decide (∀ e, 0 ≤ z e) && decide (∑ e, z e = (n:ℚ)-1) &&
    decide (∀ a c : Fin n, a ≠ c →
      ∑ e ∈ G.inside (region D G z a c), z e ≤ ((region D G z a c).card:ℚ)-1)

theorem member_iff (hn : 0 < n) : member D G z = true ↔ real z ∈ G.poly := by
  have optimum (hx : ∀ e, 0 ≤ real z e) (a c : Fin n) (hac : a ≠ c) :=
    (triple G (real z) a a c).optimum hx (by norm_num : (0:ℝ) ≤ 1)
      (by simp [triple,hac]) (IntegerCut.minimum_nonneg D hx a c)
  simp only [member,Bool.and_eq_true,decide_eq_true_eq,rank_of_packing treePacking G hn]
  constructor
  · rintro ⟨⟨hx,he⟩,hr⟩
    have hz : ∀ e, 0 ≤ real z e := by intro e; unfold real; exact_mod_cast hx e
    have ht : ∑ e, real z e = (n:ℝ)-1 := by unfold real; exact_mod_cast he
    refine ⟨hz,ht,fun W hw => ?_⟩
    by_cases h : W = univ
    · subst W
      simpa [Graph.inside] using ht.le
    obtain ⟨a,ha⟩ := hw
    have hs : W ⊂ univ := ssubset_univ_iff.mpr h
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card hs)
    have hac : a ≠ c := fun e => hc (e ▸ ha)
    have hopt := (optimum hz a c hac).2 W
      ((triple_allowed G (real z) a a c W).mpr ⟨ha,ha,hc⟩)
    let V := region D G z a c
    have hr' : ∑ e ∈ G.inside V, real z e ≤ (V.card:ℝ)-1 := by
      unfold V real
      exact_mod_cast hr a c hac
    change (∑ e ∈ G.inside W, real z e) - 1*(W.card:ℝ) ≤
      (∑ e ∈ G.inside V, real z e) - 1*(V.card:ℝ) at hopt
    linarith only [hr',hopt]
  rintro ⟨hx,he,hr⟩
  refine ⟨⟨?_,?_⟩,fun a c hac => ?_⟩
  · intro e
    have h := hx e
    unfold real at h
    exact_mod_cast h
  · unfold real at he
    exact_mod_cast he
  have hv := (optimum hx a c hac).1
  have hh := hr (region D G z a c) ⟨a,((triple_allowed _ _ _ _ _ _).mp hv).1⟩
  unfold real at hh
  exact_mod_cast hh

/-- DecidablePred here is obtained from the explicit Boolean computation. -/
@[instance_reducible] def membership (hn : 0 < n) : DecidablePred (fun z => real z ∈ G.poly) :=
  fun z => decidable_of_iff (member D G z = true) (member_iff D G z hn)

theorem membership_size :
    Fintype.card (Fin n × Fin n) ≤ n^2 ∧
    Fintype.card (Node n m) ≤ n+m+2 ∧ Fintype.card (Arc n m) ≤ 3*n+3*m ∧
    ∀ a c : Fin n, ∀ i, (IntegerCut.data G z (a,a,c) i).2.2 ≤
      2^capacityBits n m (Marginal.bits z) := by
  obtain ⟨hn,ha⟩ := network_size n m
  exact ⟨by simp [sq],by omega,by omega,
    fun a c i => IntegerCut.capacity_bound le_rfl le_rfl _ i⟩

end ThinTrees.FaceAlgorithm
