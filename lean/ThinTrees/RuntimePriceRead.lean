module

public import ThinTrees.RuntimeDual
public import ThinTrees.RuntimeLeafData

@[expose] public section

/-! # Reading the edge variables and the cap multipliers

The first m columns are edge variables. The last m rows are the coordinate
upper bounds. All other columns and rows can be discarded after the solve. -/

namespace ThinTrees.Runtime.LeafLP
open CostLP DenseLP DenseLP.Binary Marginal
open Turing.MultiTapeTM ComputableInPolyTime

def extract (m : ℕ) (a : List ℚ × List ℚ) : List ℚ × List ℚ :=
  (a.1.take m,a.2.drop (a.2.length-m))

theorem extract_time {X : Type} {e : X ↪ List Bool} {m : X → ℕ}
    {a : X → List ℚ × List ℚ} (hm : ComputableInPolyTime m e encUnary)
    (ha : ComputableInPolyTime a e encAnswer) :
    ComputableInPolyTime (fun x => extract (m x) (a x)) e encAnswer :=
  (listTakeWithInput ha.fst' hm).prod (listDropWithInput ha.snd' (unary_sub' ha.snd'.length_list' hm))

variable {m : ℕ}

lemma fin_apply {α : Type} (f : Fin m → α) : (Order.fin m).elems.map f = List.ofFn f := by
  apply List.ext_getElem (by simp [Order.fin])
  intros
  simp [Order.fin]

theorem extract_spec (P : Machine) (T : Table m) (b c : QVector m)
    (is : List (T.RowId × Bool)) (js : List T.Aux)
    (hi : is.Nodup) (hi' : ∀ i, i ∈ is) (hj : js.Nodup) (hj' : ∀ j, j ∈ js)
    (hc : IsCompact {y | T.projects y}) (he : ∃ y, T.projects y ∧ ∀ i, y i ≤ real b i) :
    ∃ z p, extract m (solve P (table (is.map Sum.inl ++ List.ofFn Sum.inr)
         (List.ofFn Sum.inl ++ js.map Sum.inr) T.matrix (T.bounds b) (T.prices c))) =
          (List.ofFn z,List.ofFn p) ∧ TableSolution T b c z p := by
  let rows := (Order.mk is hi hi').sum (Order.fin m)
  let cols := (Order.fin m).sum (Order.mk js hj hj')
  obtain ⟨hf,hm⟩ := T.bounded b c hc he
  obtain ⟨u,w,hu,hp,hs,hd,h⟩ := ordered_dual P rows.elems cols.elems T.matrix (T.bounds b)
    (T.prices c) rows.nodup rows.all cols.nodup cols.all hf hm
  obtain ⟨hp',hb'⟩ := (T.feasible b _).mp hp
  refine ⟨T.edgePart u,T.capPart w,?_,⟨⟨_,hp'⟩,fun i => ?_,fun i => hs (.inr i),
    T.price_bound b c hs hd h⟩⟩
  · rw [← fin_apply, ← fin_apply (Sum.inl : Fin m → T.Cols)]
    change extract m (solve P (table rows.elems cols.elems T.matrix (T.bounds b) (T.prices c))) = _
    rw [hu]
    simp only [extract,rows,cols,Order.sum_map,fin_apply,List.length_append,List.length_ofFn,
      Nat.add_sub_cancel,List.drop_left]
    rw [List.take_left' (by simp)]
    rfl
  exact (Rat.cast_le (K := ℝ)).mp (hb' i)

end ThinTrees.Runtime.LeafLP
