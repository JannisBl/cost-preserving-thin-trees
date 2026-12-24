module

public import ThinTrees.ExecSitesStack

@[expose] public section

/-! # Correctness of the quotient traversal

A stack step performs the same restriction before contraction as the
recursive construction. The resulting numbering is witnessed by the
terminal records and the ordered sum at each tight split. -/

namespace ThinTrees.Runtime.ExecSites
open Marginal Decomposition CostLP CostLP.IntegerCut.EK
open TightSearch (oracle select_empty select_pick child_left child_right)
open Finset

variable (U : UniformProgram)
variable {n m t d : ℕ} {G : Graph (n+1) m} {B : Site.Bags n d} {H : Graph d m}
  {z : QVector m}

theorem begin_eq (G : Graph (n+1) m) (z : QVector m) (hz : real z ∈ G.poly) :
    beginAt (point G z) = ([(point G z,bags (Site.Bags.singletons n))],[]) := by
  rw [beginAt,vertices_point G z (order_bound hz),tabulate_eq]
  have he (i : Fin (n+1)) : Deletion.Round.ids {i} = [i.val] := by
    have hl := Deletion.Round.ids_length ({i} : Finset (Fin (n+1)))
    rw [card_singleton,List.length_eq_one_iff] at hl
    obtain ⟨x,hx⟩ := hl
    have hm : i.val ∈ Deletion.Round.ids {i} := by simp
    rw [hx,List.mem_singleton] at hm
    rw [hx,hm]
  simp only [bags,Site.Bags.singletons,he]

theorem raw_leaf (h : ¬ ((oracle m).candidates H z).Nonempty) (hz : real z ∈ H.poly)
    (B : Site.Bags n d) (ps acc : List Pending) :
    raw U (n+1) ((point H z,bags B)::ps,acc) = (ps,acc ++ [(point H z,bags B)]) := by
  simp [raw,select_empty U H z (order_bound hz) h]

theorem raw_split (h : ((oracle m).candidates H z).Nonempty) (hz : real z ∈ H.poly)
    (hd : 2 ≤ d) (B : Site.Bags n d) (ps acc : List Pending) :
    let S := (oracle m).pick H z h
    let D := numbering S.1 S.2
    let E := H.inside S.1
    raw U (n+1) ((point H z,bags B)::ps,acc) =
      ((point (quotient H D.left) (CostLP.restrict E z),bags (B.left D)) ::
       (point (quotient H D.right) (CostLP.restrict Eᶜ z),bags (B.right D)) :: ps,acc) := by
  intro S D E
  have hs : (maskOf S.1).isEmpty = false := by
    cases he : maskOf S.1 with
    | nil => have := mask_length S.1; rw [he,List.length_nil] at this; omega
    | cons => rfl
  simp only [raw,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,
    select_pick U H z (order_bound hz) h,show (maskOf ((oracle m).pick H z h).1).isEmpty = false from hs,
    List.tail_cons,descend]
  rw [child_left S.1 S.2,child_right S.1 S.2,merge_left B S.2,merge_right B S.2]

variable {k : ℕ}

theorem walk (r : ℕ) (H : Graph d m) (z : QVector m) (B : Site.Bags n d)
    (ps acc : List Pending) (hd : 2 ≤ d) (hr : d ≤ r) (hz : Site.Source t G B H (real z))
    (hn : n+1 ≤ k) (hv : d ≤ k) (hm : m ≤ k) (hb : Marginal.bits z ≤ k) :
    ∃ l : List Pending, ∃ L : Site.Numbered t G B H (real z),
      (step U (n+1,growth k))^[((oracle m).build r H z).1.nodes]
        ((point H z,bags B)::ps,acc) = (ps,acc ++ l) ∧
      l.map (leaf t) = records L := by
  induction r generalizing d H z B ps acc with
  | zero => omega
  | succ r ih =>
    rw [CutRoutine.build]
    by_cases h : ((oracle m).candidates H z).Nonempty
    · let S := (oracle m).pick H z h
      let D := numbering S.1 S.2
      let E := H.inside S.1
      have ht : Tight H (real z) S.1 := (oracle m).pick_tight h
      have h₂ := ht.1
      have h₃ := ht.2.1
      have he : S.1ᶜ.card + S.1.card = d := by simp
      have hl : Site.Source t G (B.left D) (quotient H D.left) (real (CostLP.restrict E z)) := by
        rw [restrict_real]; exact hz.left (rank_of_packing treePacking) D ht
      have hu : Site.Source t G (B.right D) (quotient H D.right) (real (CostLP.restrict Eᶜ z)) := by
        rw [restrict_real]; exact hz.right (rank_of_packing treePacking) D ht
      have bl := (restrict_bits E z).trans hb
      have br := (restrict_bits Eᶜ z).trans hb
      have hstep := step_of_size U (r := (n+1,growth k)) (raw_split U h hz.poly hd B ps acc)
        (push_size _ _ _ _ _ (pending_le _ hn (show S.1.card ≤ k by omega) hm bl)
          (pending_le _ hn (show S.1ᶜ.card+1 ≤ k by omega) hm br))
      obtain ⟨l,L,hleft,hL⟩ := ih _ _ _ ((point (quotient H D.right) (CostLP.restrict Eᶜ z),
        bags (B.right D))::ps) acc h₂ (by omega) hl (by omega) bl
      obtain ⟨u,R,hright,hR⟩ := ih _ _ _ ps (acc ++ l) (by omega) (by omega) hu (by omega) br
      refine ⟨l ++ u,Site.mergeSites hz D ht L R,?_,?_⟩
      · simp only [h,dite_true,Formulation.nodes]
        rw [Function.iterate_succ_apply,hstep,
          Nat.add_comm ((oracle m).build r (quotient H D.left) (CostLP.restrict E z)).1.nodes,
          Function.iterate_add_apply,hleft,hright,
          List.append_assoc]
      rw [List.map_append,hL,hR,join_eq]
    · have ht := mt ((oracle m).found (by omega) hz.poly) h
      refine ⟨[(point H z,bags B)],Site.terminalRecords hz hd ht,?_,leaf_eq hz hd ht⟩
      simp only [h,dite_false,CutRoutine.terminal,Formulation.nodes,Function.iterate_one]
      exact step_of_size U (raw_leaf U h hz.poly B ps acc)
        ((append_size _ _ _).trans (Nat.le_add_right _ _))

theorem traverse_eq (H : Graph (n+1) m) (z : QVector m) (hn : 0 < n)
    (hz : Site.Source t G (Site.Bags.singletons n) H (real z)) :
    ∃ L : Site.Numbered t G (Site.Bags.singletons n) H (real z),
      (traverse U (point H z)).map (leaf t) = records L := by
  obtain ⟨h₁,h₂,h₃⟩ := TightSearch.parameters hz.poly
  obtain ⟨l,L,he,hL⟩ := walk U (n+1) H z _ [] [] (by omega) le_rfl hz h₁ h₁ h₂ h₃
  have ht : ((oracle m).build (n+1) H z).1.nodes ≤ TightSearch.ticks (point H z) := by
    rw [TightSearch.ticks,vertices_point H z (order_bound hz.poly)]
    exact (built (oracle m) (by omega) hz.poly le_rfl).nodes
  refine ⟨L,?_⟩
  rw [traverse,begin_eq _ _ hz.poly,vertices_point H z (order_bound hz.poly),← Nat.sub_add_cancel ht,
    Function.iterate_add_apply,he,List.nil_append,Function.iterate_fixed (step_nil U _ _),hL]

end ThinTrees.Runtime.ExecSites
