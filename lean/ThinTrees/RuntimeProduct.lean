module

public import ThinTrees.RuntimeCutStack
public import ThinTrees.RuntimeInputSize

@[expose] public section

/-! # Polynomial bit time for the full recursive tight-set search

The traversal executes one guarded iteration per node. On valid points
one step appends a leaf or pushes two bounded quotient graphs. This
proves the guard inactive at each step, including in the presence of
an arbitrary pending stack and arbitrary earlier outputs.
-/

namespace ThinTrees.Runtime.TightSearch
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP CostLP.IntegerCut.EK Decomposition Marginal Finset

def itemBound (k : ℕ) := 2 * budget k + 1 + k

def growth (k : ℕ) := 8 * itemBound k + 4 + (2 * budget k + 1)

theorem growth_poly : Time.Poly growth := by
  unfold growth itemBound
  repeat' first | exact budget_poly | exact Time.Poly.id | exact Time.Poly.const _ |
    apply Time.Poly.mul | apply Time.Poly.add

variable {n m k : ℕ}

theorem item_le {G : Graph n m} {x : QVector m} (D : Label m)
    (hn : n ≤ k) (hm : m ≤ k) (hb : Marginal.bits x ≤ k) :
    (encPair (point G x,maskOf D)).length ≤ itemBound k := by
  have he : (encBits (maskOf D)).length = m := List.length_ofFn
  rw [encPair,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (point_le hn hm hb)) _) (he.le.trans hm)

private theorem push_size (p q r : Pending) (ps : List Pending) (acc : List Leaf)
    (hq : (encPair q).length ≤ itemBound k) (hr : (encPair r).length ≤ itemBound k) :
    (encStack (q::r::ps,acc)).length ≤ (encStack (p::ps,acc)).length + growth k := by
  simp only [encStack,length_encProd (encList encPair) encLeaves,encList_cons,
    List.length_append,length_delimit,growth]
  omega

private theorem append_size (p : Pending) (ps : List Pending) (acc : List Leaf) (l : Leaf)
    (hl : (encLeaf l).length ≤ budget k) :
    (encStack (ps,acc ++ [l])).length ≤ (encStack (p::ps,acc)).length + growth k := by
  simp only [encStack,encLeaves,length_encProd (encList encPair) (encList encLeaf),encList_append,
    encList_cons,encList_nil,List.length_nil,List.length_append,length_delimit,growth]
  omega

variable (U : UniformProgram)

theorem walk (r : ℕ) (G : Graph n m) (x : QVector m) (D : Label m)
    (ps : List Pending) (acc : List Leaf)
    (hp : 0 < n) (hf : n ≤ r) (hx : real x ∈ G.poly)
    (hn : n ≤ k) (hm : m ≤ k) (hb : Marginal.bits x ≤ k) :
    let P := ((oracle m).build r G x).1
    (step U (growth k))^[P.nodes] ((point G x,maskOf D)::ps,acc) =
      (ps,acc ++ leaves P D) := by
  induction r generalizing n x G D ps acc with
  | zero => omega
  | succ r ih =>
    have hbound := order_bound hx
    rw [CutRoutine.build]
    by_cases h : ((oracle m).candidates G x).Nonempty
    · let S := (oracle m).pick G x h
      let p := numbering S.1 S.2
      let A := G.inside S.1
      have ht : Tight G (real x) S.1 := (oracle m).pick_tight h
      have h₂ := ht.1
      have h₃ := ht.2.1
      have hv : S.1ᶜ.card + S.1.card = n := by simp
      have hl : real (CostLP.restrict A x) ∈ (quotient G p.left).poly := by
        rw [restrict_real]; exact p.left_feasible (rank_of_packing treePacking) hp hx ht
      have hr : real (CostLP.restrict Aᶜ x) ∈ (quotient G p.right).poly := by
        rw [restrict_real]; exact p.right_feasible (rank_of_packing treePacking) hp hx ht
      have bl := (restrict_bits A x).trans hb
      have br := (restrict_bits Aᶜ x).trans hb
      have hstep := step_of_size U (raw_split U G x D ps acc hbound hp h)
        (push_size _ _ _ _ _ (item_le _ (show S.1.card ≤ k by omega) hm bl)
          (item_le _ (show S.1ᶜ.card + 1 ≤ k by omega) hm br))
      have hleft := ih (quotient G p.left) (CostLP.restrict A x) (D ∩ A)
        ((point (quotient G p.right) (CostLP.restrict Aᶜ x),maskOf (D ∩ Aᶜ))::ps) acc
        (by omega) (by omega) hl (by omega) bl
      have hright := ih (quotient G p.right) (CostLP.restrict Aᶜ x) (D ∩ Aᶜ) ps
        (acc ++ leaves ((oracle m).build r (quotient G p.left) (CostLP.restrict A x)).1 (D ∩ A))
        (by omega) (by omega) hr (by omega) br
      simp only [h,dite_true,Formulation.nodes,leaves]
      rw [Function.iterate_succ_apply,hstep,Nat.add_comm,Function.iterate_add_apply,hleft,hright,
        List.append_assoc]
    · simp only [h,dite_false,CutRoutine.terminal,Formulation.nodes,leaves,Function.iterate_one]
      exact step_of_size U (raw_leaf U G x D ps acc hbound h)
        (append_size _ _ _ _ (leaf_le _ _ hn hm))

def ticks (z : Point) := 2 * (vertices z + 1)

def factors (z : Point) : List Leaf :=
  ((step U (growth ((encPoint z).length + 1)))^[ticks z] (start z)).2

theorem factors_time : ComputableInPolyTime (factors U) encPoint encLeaves :=
  traverse_time U (growth_poly.unary.comp (unary_succ.comp (encoding_length encPoint)))
    (unary_mul' (const 2) (unary_succ.comp vertices_time))

theorem factors_eq (G : Graph n m) (x : QVector m) (hn : 0 < n) (hx : real x ∈ G.poly) :
    factors U (point G x) = leaves ((oracle m).build n G x).1 univ := by
  obtain ⟨h₁,h₂,h₃⟩ := parameters hx
  have he := walk U n G x univ [] [] hn le_rfl hx h₁ h₂ h₃
  have ht : ((oracle m).build n G x).1.nodes ≤ ticks (point G x) := by
    rw [ticks,vertices_point G x (order_bound hx)]
    exact (built (oracle m) hn hx le_rfl).nodes
  rw [factors,start_point,← Nat.sub_add_cancel ht,Function.iterate_add_apply,he,
    List.nil_append,Function.iterate_fixed (step_nil U _ _)]

theorem product_search :
    RunsInPolyTime encPoint encLeaves (factors U) ∧
    ∀ {n m : ℕ} (G : Graph n m) (x : QVector m), 0 < n → real x ∈ G.poly →
      factors U (point G x) = leaves ((oracle m).build n G x).1 univ ∧
      ∀ y, ((oracle m).build n G x).1.projects y ↔ y ∈ G.face (real x) := by
  refine ⟨runs_iff.mpr (factors_time U),?_⟩
  intro n m G x hn hx
  exact ⟨factors_eq U G x hn hx,(built (oracle m) hn hx le_rfl).formulation.exact⟩

end ThinTrees.Runtime.TightSearch
