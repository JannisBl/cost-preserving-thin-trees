module

public import ThinTrees.ExecFaceLabels

@[expose] public section

/-! # From labels to ordered marked records

Read the first eligible edge record in panel order. Its site index
gives the matching color. Its site-local index names the demanded
edge in that quotient. -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encPairs)
open Deletion.Metric (Input encInput Key encKey Tag encTag data rows tag key)
open LeafLP (Order encPair)
open Finset Form Form.Prices

abbrev Address := ℕ × ℕ
abbrev Mark := Label × ℕ × Address
abbrev encMark := encProd encLabel (encProd encUnary encPair)
abbrev encMarks := encList encMark
abbrev Record := Tag × Address
abbrev encRecord := encProd encTag encPair
abbrev encRecords := encList encRecord
abbrev Panel := Input × List Address
abbrev encPanel := encProd encInput encPairs

def emptyRecord : Record := ((false,(0,0),0,0),0,0)

def incident (E : List Record) (l : Label) : Mark :=
  let r := (E.filter fun r => isEnd l r.1).headD emptyRecord
  (l,if l.2 = r.1.2.2.1 then r.1.2.2.2 else r.1.2.2.1,r.2)

def members (u : Panel) (c : ℕ) :=
  (labels u.1 c).map (incident ((rows u.1).zip u.2))

theorem incident_time : ComputableInPolyTime (fun p => incident p.1 p.2)
    (encProd encRecords encLabel) encMark := by
  have h := fst encLabel encRecord
  have ht := isEnd_time.comp (h.prod (snd encLabel encRecord).fst')
  have hl := snd encRecords encLabel
  have hr := (headD emptyRecord (encA := encRecord)).comp (filterWith ht hl (fst encRecords encLabel))
  have hs := hr.fst'.snd'.snd'
  have hy := ite_decide (hl.snd'.decide_eq' hs.fst') hs.snd' hs.fst'
  exact hl.prod (hy.prod hr.snd')

theorem members_time : ComputableInPolyTime (fun p => members p.1 p.2)
    (encProd encPanel encUnary) encMarks := by
  have hu := fst encPanel encUnary
  have hr := Deletion.Metric.rows_time.comp hu.fst'
  exact mapWith incident_time ((zip encTag encPair).comp (hr.prod hu.snd'))
    (labels_time.comp (hu.fst'.prod (snd _ _)))

section Spec
variable {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Prices.Data P} {Q : Blocks P}
  (L : Order P.Edge) (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n)
  (hd : Tour.Metric (Prices.d Q)) (hQ : Form.Test Q) (c : Fin (Center.quotaQ t))

def addr (P : Pool T) (e : P.Edge) : Address := (e.1.val,e.2.val)

def panel (L : Order P.Edge) (R : Prices.Data P) : Panel := (data L R,L.elems.map (addr P))

def item (i : ↥(Center.kept R b ht c)) : Mark :=
  let w := Center.recordAt h ht hn hd hQ L.all c i
  (mark i.val,w.2.val,addr P w.1)

theorem item_injective : Function.Injective (item L h ht hn hd hQ c) :=
  fun _ _ he => Subtype.ext (mark_injective (congrArg Prod.fst he))

theorem incident_eq (i : ↥(Center.kept R b ht c)) :
    incident ((rows (data L R)).zip (L.elems.map (addr P))) (mark i.val) =
      item L h ht hn hd hQ c i := by
  let w := Center.recordAt h ht hn hd hQ L.all c i
  have hf : Center.first R b L.elems i.val = some w :=
    (Option.some_get _).symm
  rw [Center.first] at hf
  cases hh : L.elems.find? (Center.matchesQ R b i.val) with
  | none =>
    rw [hh] at hf
    contradiction
  | some e =>
    rw [hh,Option.map_some] at hf
    have hm (a : P.Edge) : isEnd (mark i.val) (tag R b a) = Center.matchesQ R b i.val a :=
      isEnd_eq _ _ _
    rw [incident,Deletion.Metric.rows_eq L h hd,List.zip_map']
    simp only [List.headD_eq_head?,List.head?_filter,List.find?_map,Function.comp_def,
      hm,hh,Option.map_some,Option.getD_some]
    change _ = (mark i.val,w.2.val,addr P w.1)
    rw [← Option.some.inj hf]
    by_cases he : e ∈ highQ R
    · simp [mark,tag,he,Center.orient,Fin.val_inj,apply_ite Fin.val]
    have hs := List.find?_some hh
    rw [Center.matchesQ,decide_eq_true_eq] at hs
    exact (he hs.1).elim

theorem members_order :
    ∃ u : Order ↥(Center.kept R b ht c),
      members (panel L R) c.val = u.elems.map (item L h ht hn hd hQ c) := by
  obtain ⟨u,hu⟩ := label_order L h hd ht c
  refine ⟨u,?_⟩
  simp only [members,panel,hu,List.map_map,Function.comp_def,incident_eq L h ht hn hd hQ c]

end Spec
end ThinTrees.Runtime.Centers
