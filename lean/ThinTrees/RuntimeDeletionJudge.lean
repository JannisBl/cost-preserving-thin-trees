module

public import ThinTrees.RuntimeDeletionTails
public import ThinTrees.RuntimeDeletionGuard
public import ThinTrees.CutScale

@[expose] public section

/-! # Guarded separation for the proposal controller

The Boolean indicates whether the controller may continue. If so, the
empty list means that the demand test passed, and a singleton contains
the first valid split. No demand is solved when there are no pairs.
-/

namespace ThinTrees.Runtime.Deletion
open Site DenseLP Turing.MultiTapeTM ComputableInPolyTime

abbrev Verdict := Bool × Round.Shores
abbrev encVerdict := encProd encBool Round.encShores

def judge (B : Machine) (x : Args) : Verdict :=
  if Refined.gate x.2.1 then
    if x.2.2.length = 0 then (true,[]) else
      let l := separate B x
      if l.all (fun p => Guard.valid x.1 x.2.1 p.1 p.2) then (true,l) else (false,[])
  else (false,[])

theorem judge_time (B : Machine) : ComputableInPolyTime (judge B) encArgs encVerdict := by
  have hx := id' (encIn := encArgs)
  have h := fst encArgs (encProd encIds encIds)
  have hp := snd encArgs (encProd encIds encIds)
  have hl := separate_time B
  have hv := Guard.valid_time h.fst' h.snd'.fst' hp.fst' hp.snd'
  have ht := allWith hv id' hl
  exact (Guard.gate_time.comp hx.snd'.fst').ite
    (ite_decide (hx.snd'.snd'.length_list'.decide_eq' (const 0)) (const (true,[]))
      (ht.ite ((const true).prod hl) (const (false,[])))) (const (false,[]))

variable {n m N t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (A : Refined T) (i : Fin A.q) (M : Demand (A.site i) N) (B : Machine)

def Correct (M : Demand (A.site i) N) (v : Verdict) : Prop :=
  (v = (true,[]) ∧ (0 < N → M.Certificate G t)) ∨
  ∃ U W, v = (true,[(Round.ids U,Round.ids W)]) ∧ (A.site i).Test t (tau t) U W

theorem judge_spec :
    (judge B (args M t) = (false,[]) ∧ ¬ (Refined.Gate t ∧ Demand.SmallLoss t)) ∨
      Correct A i M (judge B (args M t)) := by
  have ht : (args M t).2.1 = t := rfl
  have hn : (args M t).2.2.length = N := List.length_ofFn
  have hg : (args M t).1 = graph (A.site i).H := rfl
  simp only [judge,ht,hn,hg]
  by_cases h : Refined.Gate t
  · have hgate : Refined.gate t = true := (Refined.gate_iff t).mpr h
    rw [ite_eq_left hgate]
    by_cases hN : N = 0
    · rw [ite_eq_left hN]
      exact .inr (.inl ⟨rfl,fun h => by omega⟩)
    rw [ite_eq_right hN]
    have hp := Nat.pos_of_ne_zero hN
    have hc := A.site_connected i h.pos h.large
    have hs := (A.ready i).sparse
    let F := forests h.pos hc hs
    let R := F.rooted
    rw [separate,assign_spec M h.pos hc hs]
    rcases scan_spec B M R with ⟨he,hm⟩|⟨_,D,_,v,_,_,hd,he,_,hw,_⟩
    · have ht' : Round.check B (input M R) = [] := by rw [Round.check,he]; rfl
      simp only [R,F] at ht'
      rw [ht']
      exact .inr (.inl ⟨rfl,fun _ => hm.certificate (A.ready i).compat hp h.k_le⟩)
    let z := Demand.Rounding.refineLP M R D v hp
    have ht' : Round.check B (input M R) = [(Round.ids z.1,Round.ids z.2)] := by
      rw [Round.check,he,List.map_singleton]
      exact congrArg (fun p => [p]) (Round.split_spec M R D v hp)
    change _ ∨ Correct A i M _
    rw [show Round.check B (input M (forests h.pos hc hs).rooted) = _ from ht']
    simp only [List.all_cons,List.all_nil,Bool.and_true]
    split
    · rename_i hz
      exact .inr (.inr ⟨z.1,z.2,rfl,(Guard.valid_spec _ _ _ _).mp hz⟩)
    rename_i hz
    left
    refine ⟨rfl,fun hh => ?_⟩
    exact hz ((Guard.valid_spec _ _ _ _).mpr (Demand.Rounding.refineLP_spec M R D v hp hh.2 h.tau_le hd hw))
  have hgate : Refined.gate t ≠ true := fun hh => h ((Refined.gate_iff t).mp hh)
  rw [ite_eq_right hgate]
  exact .inl ⟨rfl,fun hh => h hh.1⟩

theorem separation (B : Machine) :
    RunsInPolyTime encArgs encVerdict (judge B) ∧
    ∀ᶠ t : ℕ in Filter.atTop, ∀ {n m N : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
      {T : Pack G x t} (A : Refined T) (i : Fin A.q) (M : Demand (A.site i) N),
      Correct A i M (judge B (args M t)) := by
  refine ⟨runs_iff.mpr (judge_time B),?_⟩
  filter_upwards [tau_small,saving,Demand.small_loss] with t ht hs hl
  intro n m N G x T A i M
  exact (judge_spec A i M B).resolve_left (fun h => h.2 ⟨⟨ht.1,ht.2,hs.2⟩,hl⟩)

end ThinTrees.Runtime.Deletion
