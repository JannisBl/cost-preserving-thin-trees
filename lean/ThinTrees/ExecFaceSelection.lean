module

public import ThinTrees.ExecFaceShifts

@[expose] public section

/-! # The computed shifts give a selection for the marked instance

The enumeration on tape may break ties differently from a proof using
an arbitrary equivalence of a finite type with Fin. Use the computed
enumeration in the cyclic averaging argument itself.
-/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable)
open Form Marked.Instance

def sitePairs (D : Table) (u : List Mark) (f : ℕ) :=
  let p := halves u f
  pairing D (sources D p.2 p.1) p.2

theorem sitePairs_time : ComputableInPolyTime (fun p => sitePairs p.1.1 p.1.2 p.2)
    (encProd (encProd encTable encMarks) encUnary) encArcs := by
  have h := fst (encProd encTable encMarks) encUnary
  have z := halves_time.comp (h.snd'.prod (snd (encProd encTable encMarks) encUnary))
  have y := sources_time.comp ((h.fst'.prod z.snd').prod z.fst')
  exact pairing_time.comp (h.fst'.prod (y.prod z.snd'))

noncomputable section
variable {I : Type} [DecidableEq I]

theorem cyclic_gain {S B : Finset I} {v : I → I → ℝ} {g : I → I}
    (hg : BestShift S B v g) (a : ℝ) (hmean : ∀ i ∈ S, B.card * a ≤ ∑ j ∈ B, v i j) :
    (∀ i ∈ S, g i ∈ B) ∧ Set.InjOn g ↑S ∧ S.card * a ≤ ∑ i ∈ S, v i (g i) := by
  obtain ⟨hn,b,pos,k,rfl,hk⟩ := hg
  let := hn
  let u := fun (l : Fin B.card) (i : I) =>
    if hi : i ∈ S then (b (pos ⟨i,hi⟩ + l)).val else i
  refine ⟨fun i hi => ?_,?_,?_⟩
  · simp only [dite_eq_left hi]; exact Subtype.property _
  · intro i hi j hj heq
    change i ∈ S at hi
    change j ∈ S at hj
    simp only [dite_eq_left hi,dite_eq_left hj] at heq
    exact congrArg Subtype.val (pos.injective (add_right_cancel (b.injective (Subtype.ext heq))))
  have htot : (∑ _k : Fin B.card, (S.card:ℝ) * a) ≤ ∑ l, ∑ i ∈ S, v i (u l i) := by
    rw [Finset.sum_comm (f := fun k i => v i (u k i))]
    calc
      _ = ∑ _i ∈ S, (B.card:ℝ) * a := by simp; ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => (hmean i hi).trans ?_
        have hc := ((Equiv.addLeft (pos ⟨i, hi⟩)).trans b).sum_comp (fun j => v i j.val)
        rw [Finset.sum_coe_sort] at hc
        simpa only [u,dite_eq_left hi,Equiv.trans_apply,Equiv.coe_addLeft] using hc.symm.le
  obtain ⟨l,_,hmean'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  exact hmean'.trans (hk l)

variable {q n : ℕ} [Fintype I] {M : Marked.Instance I (Fin q) (Vertex n)}

theorem selected_gain (G : Groups M) (h : M.Geometry) (f : Fin q) (S : Finset I) (g : I → I)
    (hs : G.Selected f S g) :
    (∀ i ∈ S, M.color i = f ∧ M.color (g i) = f ∧ g i ∉ S) ∧
    Set.InjOn g ↑S ∧ 3 / 32 * M.κ * G.budget f ≤ M.coefficient S.card * ∑ i ∈ S, M.term M.d i (g i) := by
  rcases hs with ⟨hr,rfl⟩|⟨R,hr,he,hb,hg⟩
  · simp [Groups.budget,hr]
  have hh : S.Nonempty := he.symm ▸ G.member hr
  have hsub : S ⊆ G.big f := by rw [he]; exact Finset.filter_subset _ _
  have htop : S ⊆ G.top f := hsub.trans (Finset.filter_subset _ _)
  obtain ⟨hu,hinj,hgain⟩ := cyclic_gain hg (3 * R / 16) (fun i hi => by
    rw [← (Finset.mem_filter.mp (show i ∈ G.group f R from he ▸ hi)).2]
    exact G.mean_gain h (hsub hi))
  refine ⟨fun i hi => ?_,hinj,?_⟩
  · obtain ⟨hm,hnot⟩ := Finset.mem_sdiff.mp (hu i hi)
    exact ⟨(Finset.mem_filter.mp (G.sub f (htop hi))).2, (Finset.mem_filter.mp hm).2,
      fun hgi => hnot (htop hgi)⟩
  rw [← hb,Groups.size,← he]
  exact Groups.scaled_gain h (Finset.card_pos.mpr hh) (G.R_info h hr).1 hgain

namespace Chart
variable (a : Chart M) (f : Fin q)

theorem site_spec :
    ∃ (g : I → I) (s : Fin (a.S f).toFinset.card ≃ ↥((a.S f).toFinset)),
      a.groups.Selected f (a.S f).toFinset g ∧
      sitePairs a.D (a.order.elems.map a.e) f.val =
        List.ofFn fun j => (a.e (s j).val,a.e (g (s j).val)) := by
  obtain ⟨s,hs⟩ := enumerate (a.block_nodup f (winner (a.observed f))) (S := (a.S f).toFinset) rfl
  change a.S f = _ at hs
  have hx : (a.S f).map a.e = named s a.e := by
    exact (congrArg (List.map a.e) hs).trans List.map_ofFn
  rw [sitePairs,a.halves_eq f]
  change ∃ _ _, _ ∧ pairing a.D (sources a.D (a.bottom f) (a.upper f)) (a.bottom f) = _
  rw [a.sources_eq f,hx]
  rcases a.S_spec f with ⟨hr,he⟩|⟨x,hx',he,hb⟩
  · refine ⟨id,s,.inl ⟨hr,he⟩,?_⟩
    apply List.ext_getElem
    · simp [pairing,arcs,named,he]
    intro j hj
    simp [pairing,arcs,named,he] at hj
  obtain ⟨b,hl⟩ := enumerate (List.nodup_append.mp (a.halves_nodup f)).2.1 (a.B_set f)
  have hy : a.bottom f = named b a.e :=
    (congrArg (List.map a.e) hl).trans List.map_ofFn
  have hc : (a.S f).toFinset.card ≤ (a.U.bot f).card := by
    rw [he]
    exact (Finset.card_le_card ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _))).trans (a.groups.sizes f).1
  have hp : (a.S f).toFinset.Nonempty := he.symm ▸ a.groups.member hx'
  let : NeZero (a.U.bot f).card := ⟨((Finset.card_pos.mpr hp).trans_le hc).ne'⟩
  obtain ⟨g,hg,hp⟩ := a.pairing_spec s b hc
  refine ⟨g,s,.inr ⟨x,hx',he,hb,hg⟩,?_⟩
  rw [hy]
  exact hp

theorem selection :
    ∃ (L : Selection M) (s : ∀ f, Fin (L.S f).card ≃ ↥(L.S f)),
      ∀ f, sitePairs a.D (a.order.elems.map a.e) f.val =
        List.ofFn fun j => (a.e (s f j).val,a.e (L.g f (s f j).val)) := by
  choose g s hs ht using a.site_spec
  have hp := fun f => selected_gain a.groups a.geom f _ _ (hs f)
  exact ⟨⟨a.groups,fun f => (a.S f).toFinset,g,fun f => (hp f).1,fun f => (hp f).2.1,
    hs,fun f => (hp f).2.2⟩,s,ht⟩

end Chart
end
end ThinTrees.Runtime.Centers
