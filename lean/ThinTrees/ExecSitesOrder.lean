module

public import ThinTrees.ExecSitesData

@[expose] public section

/-! # Prefix sums and row order

The dependent index of a record is the sum of the preceding row lengths
plus its local index. The same identity handles multiplicities, ordered
quotient expansions and reading the final penalty vector. -/

namespace ThinTrees.Runtime.ExecSites

theorem prefix_sum {m : ℕ} (b : Fin m → ℕ) (i : Fin m) :
    ((List.ofFn b).take i.val).sum =
      ∑ j : Fin i.val, b (Fin.castLE i.isLt.le j) := by
  have h : (List.ofFn b).take i.val = List.ofFn (fun j => b (Fin.castLE i.isLt.le j)) := by
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp
  rw [h,List.sum_ofFn]

theorem flatten_row {α : Type} (l : List (List α)) (i : ℕ) (hi : i < l.length)
    (j : ℕ) (hj : j < l[i].length)
    (h : ((l.map List.length).take i).sum+j < l.flatten.length) :
    l.flatten[((l.map List.length).take i).sum+j] = l[i][j] := by
  have he := (List.drop_sum_flatten l i).trans
    (congrArg List.flatten (List.drop_eq_getElem_cons hi))
  have hj' : j < (l.flatten.drop ((l.map List.length).take i).sum).length := by
    rw [List.length_drop]; omega
  rw [← List.getElem_drop (h := hj')]
  simp only [he,List.flatten_cons,List.getElem_append_left hj]

theorem ofFn_sigma {α : Type} {m : ℕ} (b : Fin m → ℕ) (f : (Σ i, Fin (b i)) → α) :
    (List.ofFn (fun i => List.ofFn (fun j => f ⟨i,j⟩))).flatten =
      List.ofFn (fun k => f (finSigmaFinEquiv.symm k)) := by
  let l := List.ofFn (fun i => List.ofFn (fun j => f ⟨i,j⟩))
  have hl : l.map List.length = List.ofFn b := by
    simp only [l,List.map_ofFn,Function.comp_def,List.length_ofFn]
  apply List.ext_getElem (by rw [List.length_flatten,hl,List.sum_ofFn,List.length_ofFn])
  intro i hi hi'
  have hk : i < ∑ j, b j := by simpa only [List.length_ofFn] using hi'
  obtain ⟨⟨a,j⟩,he⟩ := (finSigmaFinEquiv (n := b)).surjective ⟨i,hk⟩
  rw [List.getElem_ofFn,← he,Equiv.symm_apply_apply]
  have ha : a.val < l.length := by simpa only [l,List.length_ofFn] using a.isLt
  have hj : j.val < l[a.val].length := by
    simp only [l,List.getElem_ofFn,List.length_ofFn]; exact j.isLt
  have hv : ((l.map List.length).take a.val).sum+j.val = i := by
    rw [hl,prefix_sum]
    exact (finSigmaFinEquiv_apply ⟨a,j⟩).symm.trans (congrArg Fin.val he)
  have h := flatten_row l a.val ha j.val hj (by rw [hv]; exact hi)
  have hh : l.flatten[i] = l[a.val][j.val] := by simpa only [hv] using h
  exact hh.trans (by simp [l])

end ThinTrees.Runtime.ExecSites
