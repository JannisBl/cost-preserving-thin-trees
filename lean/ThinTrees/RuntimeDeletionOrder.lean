module

public import ThinTrees.RuntimeDeletionData

@[expose] public section

/-! # Exact agreement of list order and sparse row construction

Codes for the three kinds of columns are injective. In particular
the length row keeps repeated pairs of terminals.
-/

namespace ThinTrees.Runtime.Deletion
open Site Site.Demand
open LeafLP (Order)

def cols (r e : ℕ) : Order (Col r e) :=
  let vs := Order.fin r
  (vs.prod vs).sum ((Order.fin e).sum vs)

def idx (r e : ℕ) : Order (Idx r e) :=
  let vs := Order.fin r
  let ps := vs.prod vs
  vs.sum (ps.sum ((vs.prod ps).sum (vs.sum ((Order.fin e).sum Order.one))))

def tests (r e : ℕ) : Order ((Col r e ⊕ Idx r e) × Bool) :=
  ((cols r e).sum (idx r e)).prod Order.both

variable {r e : ℕ}

def code : Col r e → Code
  | .inl (i,j) => dist i.val j.val
  | .inr (.inl a) => link a.val
  | .inr (.inr i) => penalty i.val

theorem code_injective : Function.Injective (code (r := r) (e := e)) := by
  rintro (⟨i,j⟩|a|i) (⟨i',j'⟩|a'|i') h <;>
    simp [code,dist,link,penalty,Fin.val_inj] at h ⊢ <;> assumption

theorem product_spec (r : ℕ) : (List.range r).product (List.range r) =
    ((Order.fin r).prod (Order.fin r)).elems.map (fun p => (p.1.val,p.2.val)) := by
  rw [Order.prod_map,Order.fin_map]

theorem triple_spec (r : ℕ) :
    (List.range r).product ((List.range r).product (List.range r)) =
    ((Order.fin r).prod ((Order.fin r).prod (Order.fin r))).elems.map
      (fun p => (p.1.val,p.2.1.val,p.2.2.val)) := by
  exact LeafLP.slots_spec r r

theorem columns_spec (r e : ℕ) : columns r e = (cols r e).elems.map code := by
  simp only [columns,cols,Order.sum_map,product_spec]
  simp only [← Order.fin_map,List.map_map,Function.comp_def]
  rfl

def sparse (a : Row (Col r e)) : Sparse :=
  (a.left.map code,a.right.map code,a.eq,a.one)

variable {n m N t : ℕ} {P : Site n m} (M : Demand P N) (A : Tails P t) (D : Deleted P)

@[simp] theorem removed_spec (i : Fin (P.rank+1)) :
    removed (deleted D) i.val = true ↔ i ∈ D := by
  simp [removed,deleted,← Nat.pos_iff_ne_zero,List.count_pos_iff,Fin.val_inj]

@[simp] theorem live_spec (e : Fin P.ne) :
    live (deleted D) ((P.H.src e).val,(P.H.dst e).val) = true ↔ e ∈ Metric.live P D := by
  simp [live,Metric.live,← Bool.not_eq_true]

theorem switch_spec (e : Fin P.ne) :
    switch (input M A) (deleted D) e.val = (A.switch D e).val := by
  simp only [switch,input,lookup,removed_spec,Tails.switch,apply_ite Fin.val]

theorem connection_spec (e : Fin P.ne) :
    connection (input M A) (deleted D) e.val =
      sparse ((instanceLP M A D).rows (.inr (.inr (.inr (.inr (.inl e)))))) := by
  simp only [connection,input,lookup,live_spec,instanceLP,Sum.elim_inl,Sum.elim_inr]
  split <;> rfl

theorem normalization_spec :
    normalization (input M A) (deleted D) =
      sparse ((instanceLP M A D).rows (.inr (.inr (.inr (.inr (.inr ())))))) := by
  change (List.map (fun p => dist (switch (input M A) (deleted D) p.1)
      (switch (input M A) (deleted D) p.2))
    (List.ofFn fun i => ((M.record (i,true)).val,(M.record (i,false)).val)),[],true,true) = _
  simp only [List.map_ofFn,Function.comp_def,switch_spec,sparse,instanceLP,Sum.elim_inr]
  rfl

theorem rows_spec : rows (input M A) (deleted D) =
    (idx (P.rank+1) P.ne).elems.map (fun i => sparse ((instanceLP M A D).rows i)) := by
  have hn : (deleted D).length ≠ 0 ↔ D.Nonempty := by
    simp [deleted]
  have hz (i : Fin (P.rank+1)) : zero (deleted D) i.val =
      sparse ((instanceLP M A D).rows (.inr (.inr (.inr (.inl i))))) := by
    simp only [zero,hn,instanceLP,Sum.elim_inl,Sum.elim_inr]
    split <;> rfl
  have h1 : (input M A).1 = P.rank+1 := rfl
  have h2 : (input M A).2.2.1.length = P.ne := List.length_ofFn
  simp only [rows,h1,h2,idx,Order.sum_map,triple_spec]
  simp only [product_spec]
  simp only [← Order.fin_map,
    List.map_map,Function.comp_def,hz,connection_spec,normalization_spec]
  rfl

theorem prices_spec : prices (input M A) (deleted D) =
    (cols (P.rank+1) P.ne).elems.map (instanceLP M A D).prices := by
  have h (i : Fin (P.rank+1)) : (if removed (deleted D) i.val then (0:ℚ) else t) =
      ((instanceLP M A D).prices (.inr (.inr i))) := by
    simp [removed_spec,Table.prices,instanceLP]
  simp only [prices,input,cols,Order.sum_map,product_spec]
  simp only [← Order.fin_map,
    List.map_map,List.map_ofFn,Function.comp_def,h,live_spec]
  simp only [List.ofFn_eq_map,Table.prices,instanceLP,Sum.elim_inl,Sum.elim_inr,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

end ThinTrees.Runtime.Deletion
