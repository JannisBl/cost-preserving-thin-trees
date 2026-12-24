module

public import ThinTrees.FormTimePacking

@[expose] public section

/-! # Peeling the first overfull ball

The computation needs only the matrix of neighbor bits. A list records
the anchor and the full set removed in each successful scan. The proof
turns this list into the geometric clusters used in the tour estimate.
-/

namespace ThinTrees.Form.Prices.Center
open Tour Finset
variable {V : Type} [LinearOrder V] [Fintype V] {d : V → V → ℝ}
  {a : V → V → Bool} {u r : ℝ} {N : ℕ} {B : Finset V}

def crowded (a : V → V → Bool) (N : ℕ) (B : Finset V) :=
  univ.filter fun v => N ≤ (neighbors a B v).card

def peel (a : V → V → Bool) (N : ℕ) : ℕ → Finset V → List (V × Finset V) × Finset V
  | 0, B => ([],B)
  | l+1, B =>
    let A := crowded a N B
    if h : A.Nonempty then
      let v := A.min' h
      let C := neighbors a B v
      let y := peel a N l (B \ C)
      ((v,C) :: y.1,y.2)
    else ([],B)

theorem peel_length (a : V → V → Bool) (N l : ℕ) (B : Finset V) :
    (peel a N l B).1.length ≤ l := by
  induction l generalizing B with
  | zero => simp [peel]
  | succ l ih =>
    simp only [peel]
    split
    · exact Nat.succ_le_succ (ih _)
    simp

open scoped Classical

noncomputable def clusters (r : ℝ) (S : List (V × Finset V)) : Finset (Cluster V) :=
  (S.map fun z => (⟨r,z.1,z.2⟩ : Cluster V)).toFinset

omit [Fintype V] in
theorem peel_step (hu : 1 ≤ u) (hr : 0 < r) (hN : (N:ℝ) = 640000000 * u)
    (hsep : Separated d (separation u * r) B)
    (hfar : ∀ x ∈ B, ∃ y, separation u * r / 10 < d x y)
    {v : V} (hv : N ≤ (nearby d r B v).card) {S : Finset (Cluster V)} {X : Finset V}
    (hS : Split d u r N (B \ nearby d r B v) S X) :
    Split d u r N B (insert ⟨r,v,nearby d r B v⟩ S) X := by
  let C := nearby d r B v
  have hc : C ⊆ B := filter_subset _ _
  have hu' : 0 < u := by linarith
  have hpos : 0 < (N:ℝ) := by rw [hN]; positivity
  have hne : C.Nonempty := card_pos.mp ((Nat.cast_pos.mp hpos).trans_le hv)
  have htt := sdiff_ssubset hc hne
  let c : Cluster V := ⟨r,v,C⟩
  have hg : Good d (separation u) c := by
    refine ⟨hr,?_,fun x hx => (mem_filter.mp hx).2,fun x hx => hfar x (hc hx),
      fun x hx y hy => hsep x (hc hx) y (hc hy)⟩
    change 2002*r ≤ (C.card : ℝ) * (separation u * r / 10) / 2
    have hn : (N:ℝ) ≤ C.card := by exact_mod_cast hv
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (by have := sep_pos hu; positivity)) (by norm_num))
    rw [hN,separation]
    field_simp
    linarith
  have hd (b : Cluster V) (hb : b ∈ S) : Disjoint c.points b.points :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp ((hS.clusters b hb).2.1 he')).2 he
  have hnot : c ∉ S := fun h => hne.ne_empty (disjoint_self.mp (hd c h))
  refine ⟨hS.sub.trans htt.1,hS.sparse,?_,?_,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ⟨rfl,hc,hg⟩
    · obtain ⟨hr',hs,hg'⟩ := hS.clusters b hb
      exact ⟨hr',hs.trans htt.1,hg'⟩
  · intro b hb b' hb' hne'
    rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hb' with rfl|hb'
    · exact False.elim (hne' rfl)
    · exact hd _ hb'
    · exact (hd _ hb).symm
    · exact hS.disjoint _ hb _ hb' hne'
  · rw [sum_insert hnot]
    have ha : ((B \ C).card : ℝ) + C.card = B.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hc
    change _ = (C.card : ℝ)*r + _ + _
    linarith only [hS.account,congrArg (fun z : ℝ => z*r) ha]

theorem peel_spec (ha : Within a d (1000*r)) (hu : 1 ≤ u) (hr : 0 < r)
    (hN : (N:ℝ) = 640000000 * u) (hsep : Separated d (separation u * r) B)
    (hfar : ∀ x ∈ B, ∃ y, separation u * r / 10 < d x y)
    {l : ℕ} (hl : B.card ≤ l) :
    Split d u r N B (clusters r (peel a N l B).1) (peel a N l B).2 := by
  have hpos : 0 < N := by
    have he : 0 < (N:ℝ) := by rw [hN]; linarith
    exact_mod_cast he
  induction l generalizing B with
  | zero =>
    have he : B = ∅ := card_eq_zero.mp (by omega)
    subst B
    simp only [peel,clusters,List.map_nil,List.toFinset_nil]
    exact ⟨Subset.rfl,fun v => by simpa [nearby] using hpos,by simp,by simp,by simp⟩
  | succ l ih =>
    simp only [peel]
    split
    · rename_i h
      let v := (crowded a N B).min' h
      have hv : N ≤ (nearby d r B v).card := by
        rw [← neighbors_eq ha]
        exact (mem_filter.mp (min'_mem _ h)).2
      have hc : nearby d r B v ⊆ B := filter_subset _ _
      have hs := sdiff_ssubset hc (card_pos.mp (hpos.trans_le hv))
      have hh := card_lt_card hs
      have hS := ih (B := B \ nearby d r B v)
        (fun x hx y hy => hsep x (hs.1 hx) y (hs.1 hy))
        (fun x hx => hfar x (hs.1 hx)) (by omega)
      simp only [neighbors_eq ha,clusters,List.map_cons,List.toFinset_cons]
      exact peel_step hu hr hN hsep hfar hv hS
    rename_i h
    have hh : Sparse d r N B := by
      intro v
      by_contra! hv
      rw [← neighbors_eq ha] at hv
      exact h ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    simp only [clusters,List.map_nil,List.toFinset_nil]
    exact ⟨Subset.rfl,hh,by simp,by simp,by simp⟩

end ThinTrees.Form.Prices.Center
