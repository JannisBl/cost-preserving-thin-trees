module

public import ThinTrees.ExecFaceGroups

@[expose] public section

/-! # Enumerate all offsets of the bottom list and maximize the sum of gains -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable read read_time)
open Form Marked.Instance

abbrev Arc := Mark × Mark
abbrev encArc := encProd encMark encMark
abbrev encArcs := encList encArc

def arcs (S B : List Mark) (k : ℕ) :=
  (List.range S.length).map fun j =>
    (S.getD j default, B.getD ((j+k)%B.length) default)

def gain (d : Table) (a : Arc) :=
  read d a.1.1.2 a.2.1.2 - read d a.1.1.2 a.1.2.1 - read d a.2.1.2 a.2.2.1

def value (d : Table) (S B : List Mark) (k : ℕ) :=
  ((arcs S B k).map (gain d)).sum

def offset (d : Table) (S B : List Mark) :=
  (peaks (List.range B.length) (value d S B)).headD 0

def pairing (d : Table) (S B : List Mark) := arcs S B (offset d S B)

abbrev Draft := Table × List Mark × List Mark
abbrev encDraft := encProd encTable (encProd encMarks encMarks)

theorem arcs_time :
    ComputableInPolyTime (fun p => arcs p.1.1 p.1.2 p.2)
      (encProd (encProd encMarks encMarks) encUnary) encArcs := by
  unfold arcs
  apply listTabulate (fst _ _).fst'.length_list'
  have p := fst (encProd (encProd encMarks encMarks) encUnary) encUnary
  have j := snd (encProd (encProd encMarks encMarks) encUnary) encUnary
  exact (listGetDWithInput p.fst'.fst' j default).prod
    (listGetDWithInput p.fst'.snd' (unary_mod' (unary_add' j p.snd') p.fst'.snd'.length_list') default)

theorem gain_time :
    ComputableInPolyTime (fun p => gain p.1 p.2) (encProd encTable encArc) encRat := by
  have h := fst encTable encArc
  have i := (snd encTable encArc).fst'
  have j := (snd encTable encArc).snd'
  exact rat_sub' (rat_sub' (read_time h i.fst'.snd' j.fst'.snd')
    (read_time h i.fst'.snd' i.snd'.fst')) (read_time h j.fst'.snd' j.snd'.fst')

theorem value_time :
    ComputableInPolyTime (fun p => value p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd encDraft encUnary) encRat := by
  have h := fst encDraft encUnary
  exact rat_sum.comp (mapWith gain_time h.fst' (arcs_time.comp (h.snd'.prod (snd _ _))))

theorem pairing_time :
    ComputableInPolyTime (fun p => pairing p.1 p.2.1 p.2.2) encDraft encArcs := by
  have h := snd encTable (encProd encMarks encMarks)
  have l := (range.comp h.snd'.length_list')
  have k := (headD (0:ℕ) (encA := encUnary)).comp
    (peaks_time (v := fun p : Draft => value p.1 p.2.1 p.2.2) l id' value_time)
  exact arcs_time.comp (h.prod k)

noncomputable section
variable {I : Type} [DecidableEq I]

theorem enumerate {l : List I} {S : Finset I} (h : l.Nodup) (hs : l.toFinset = S) :
    ∃ f : Fin S.card ≃ ↥S, l = List.ofFn (fun j => (f j).val) := by
  have hc : l.length = S.card := by rw [← hs,List.toFinset_card_of_nodup h]
  have mem (i : I) : i ∈ S ↔ i ∈ l := by rw [← hs,List.mem_toFinset]
  let g := fun j : Fin S.card => (⟨l.get (Fin.cast hc.symm j), by
    rw [mem]
    exact l.get_mem _⟩ : ↥S)
  have hg : Function.Bijective g := by
    constructor
    · intro i j he
      have he' := h.get_inj_iff.mp (congrArg Subtype.val he)
      exact Fin.ext (congrArg (@Fin.val l.length) he')
    intro i
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((mem _).mp i.property)
    exact ⟨Fin.cast hc j,Subtype.ext hj⟩
  refine ⟨Equiv.ofBijective g hg,?_⟩
  exact ((List.ofFn_congr hc l.get).symm.trans (List.ofFn_get l)).symm

variable {S B : Finset I} [NeZero B.card] (s : Fin S.card ≃ ↥S)
    (b : Fin B.card ≃ ↥B) (hc : S.card ≤ B.card)

def shift (k : Fin B.card) (i : I) : I :=
  if hi : i ∈ S then (b (Fin.castLE hc (s.symm ⟨i,hi⟩) + k)).val else i

def named (s : Fin S.card ≃ ↥S) (e : I → Mark) :=
  List.ofFn fun i => e (s i).val

omit [NeZero B.card] in
theorem arcs_eq (e : I → Mark) (k : Fin B.card) :
    arcs (named s e) (named b e) k.val =
      List.ofFn fun j => (e (s j).val, e (shift s b hc k (s j).val)) := by
  rw [arcs,named,named,List.length_ofFn,List.length_ofFn,tabulate_eq]
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [lookup]
  have ht : (j.val + k.val) % B.card = (Fin.castLE hc j + k).val := rfl
  rw [ht,lookup]
  simp [shift]

namespace Chart
variable {q n : ℕ} [Fintype I] {M : Marked.Instance I (Fin q) (Vertex n)} (a : Chart M)

omit [DecidableEq I] [Fintype I] in
theorem gain_eq (i j : I) :
    (gain a.D (a.e i,a.e j) : ℝ) = M.term M.d i j := by
  simp [gain,term,a.x,a.y,a.dist]

omit [NeZero B.card] [Fintype I] in
theorem value_eq (k : Fin B.card) :
    (value a.D (named s a.e) (named b a.e) k.val : ℝ) =
      ∑ i ∈ S, M.term M.d i (shift s b hc k i) := by
  rw [value,arcs_eq s b hc,List.map_ofFn,List.sum_ofFn,Rat.cast_sum]
  simp only [Function.comp_apply,a.gain_eq]
  have ht := s.sum_comp (fun i => M.term M.d i.val (shift s b hc k i.val))
  rw [Finset.sum_coe_sort S (fun i => M.term M.d i (shift s b hc k i))] at ht
  exact ht

omit [Fintype I] in
include hc in
theorem pairing_spec :
    ∃ g : I → I, BestShift S B (M.term M.d) g ∧
      pairing a.D (named s a.e) (named b a.e) =
      List.ofFn fun j => (a.e (s j).val, a.e (g (s j).val)) := by
  have hn : List.range (named b a.e).length ≠ [] := by
    simp [named,NeZero.ne B.card]
  let k := offset a.D (named s a.e) (named b a.e)
  have hm := pick_peak _ (value a.D (named s a.e) (named b a.e)) 0 hn
  have hk : k < B.card := by
    simpa [named,k,offset] using hm.1
  let K := (⟨k,hk⟩ : Fin B.card)
  let pos := s.symm.toEmbedding.trans (Fin.castLEEmb hc)
  refine ⟨shift s b hc K,⟨inferInstance,b,pos,K,rfl,?_⟩,arcs_eq s b hc _ K⟩
  intro j
  change ∑ i ∈ S, M.term M.d i (shift s b hc j i) ≤ ∑ i ∈ S, M.term M.d i (shift s b hc K i)
  rw [← a.value_eq s b hc j,← a.value_eq s b hc K]
  exact Rat.cast_le.mpr (hm.2 j.val (by simp [named]))

end Chart
end
end ThinTrees.Runtime.Centers
