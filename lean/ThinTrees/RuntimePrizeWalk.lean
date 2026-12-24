module

public import ThinTrees.RuntimePrizeLevels
public import ThinTrees.RuntimeTransfer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

@[expose] public section

/-! # Computing the tree walk and endpoint order

Use the first still unused incident edge in label order. A detour
inserts two entries at the first occurrence of the attachment vertex.
Thus each pass increases the encoded walk by at most the size of two
vertex names, both drawn from the input edge list.
-/

namespace ThinTrees.Runtime.PrizeWalk
open Turing.MultiTapeTM ComputableInPolyTime Marginal Finset

abbrev State := List Bool × List ℕ
abbrev encState := encProd encBits (encList encNat)
abbrev encStep := encProd encGraphData encState
abbrev encPair := encProd encNat encNat

def detour (p : ℕ × ℕ) (w : List ℕ) :=
  let j := w.idxOf p.1
  if p.1 ∈ w then w.take j ++ p.1 :: p.2 :: w.drop j else w

def visit (p : ℕ × ℕ) (w : List ℕ) :=
  if p.1 ∈ w then detour p w else detour (p.2,p.1) w

def eligible (g : GraphData) (s : State) (i : ℕ) :=
  let e := g.2.getD i (0,0)
  s.1.getD i false && decide (e.1 ∈ s.2 ∨ e.2 ∈ s.2)

def step (g : GraphData) (s : State) : State :=
  let i := Transfer.first s.1.length (eligible g s)
  if (List.range s.1.length).any (eligible g s) then
    (Forest.erase s.1 i,visit (g.2.getD i (0,0)) s.2)
  else s

def walk (p : GraphData × List Bool) :=
  if 0 < p.1.1 then ((step p.1)^[p.2.length] (p.2,[0])).2 else []

theorem detour_time : ComputableInPolyTime (fun p => detour p.1 p.2)
    (encProd encPair (encList encNat)) (encList encNat) := by
  have hp := fst encPair (encList encNat)
  have hw := snd encPair (encList encNat)
  have hi := idxOfWithInput hw hp.fst'
  exact ite_decide (ComputableInPolyTime.decide_mem hw hp.fst')
    (listAppend' (listTakeWithInput hw hi)
      (cons' hp.fst' (cons' hp.snd' (listDropWithInput hw hi)))) hw

theorem visit_time : ComputableInPolyTime (fun p => visit p.1 p.2)
    (encProd encPair (encList encNat)) (encList encNat) := by
  have hp := fst encPair (encList encNat)
  have hw := snd encPair (encList encNat)
  exact ite_decide (ComputableInPolyTime.decide_mem hw hp.fst')
    detour_time (detour_time.comp ((hp.snd'.prod hp.fst').prod hw))

theorem eligible_time : ComputableInPolyTime (fun p => eligible p.1.1 p.1.2 p.2)
    (encProd encStep encUnary) encBool := by
  have hx := fst encStep encUnary
  have hi := snd encStep encUnary
  have he := listGetDWithInput hx.fst'.snd' hi (0,0)
  have hw := hx.snd'.snd'
  exact bool_and' (bitsGetDWithInput hx.snd'.fst' hi false)
    (ComputableInPolyTime.decide_or (ComputableInPolyTime.decide_mem hw he.fst')
      (ComputableInPolyTime.decide_mem hw he.snd'))

theorem step_time : ComputableInPolyTime (fun p => step p.1 p.2) encStep encState := by
  have hs := snd encGraphData encState
  have hg := fst encGraphData encState
  have hr := unary_range' (length_bits.comp hs.fst')
  have ht := filterWithInput (test := fun p => eligible p.1 p.2) hr eligible_time
  have hi := (headD (encA := encUnary) 0).comp ht
  have he := listGetDWithInput hg.snd' hi (0,0)
  have hav := anyWithInput (test := fun p => eligible p.1 p.2) hr eligible_time
  exact hav.ite ((Forest.erase_time hs.fst' hi).prod (visit_time.comp (he.prod hs.snd'))) hs

lemma detour_le (p : ℕ × ℕ) (w : List ℕ) :
    (encList encNat (detour p w)).length ≤
      (encList encNat w).length + 2*(encNat p.1).length + 2*(encNat p.2).length + 2 := by
  have h := congrArg (fun l => (encList encNat l).length) (List.take_append_drop (w.idxOf p.1) w)
  unfold detour
  dsimp only
  split
  · simp only [encList_append,encList_cons,List.length_append,length_delimit] at h ⊢
    omega
  omega

lemma visit_le (g : GraphData) (i : ℕ) (w : List ℕ) :
    (encList encNat (visit (g.2.getD i (0,0)) w)).length ≤
      (encList encNat w).length + 2*(encGraphData g).length + 6 := by
  let p := g.2.getD i (0,0)
  have h : (encPair p).length ≤ (encGraphData g).length + 3 := by
    unfold p
    rw [List.getD_eq_getElem?_getD]
    cases he : g.2[i]? with
    | none =>
      have h0 : (encPair (0,0)).length ≤ 3 := by decide
      exact h0.trans (Nat.le_add_left _ _)
    | some e =>
      refine (length_le_encList_of_mem encPair (List.mem_of_getElem? he)).trans ?_
      simp only [encGraphData,encPair,length_encProd]
      omega
  change (encList encNat (visit p w)).length ≤ _
  simp only [encPair,length_encProd encNat encNat] at h
  unfold visit
  split
  · exact (detour_le p w).trans (by omega)
  exact (detour_le (p.2,p.1) w).trans (by dsimp only; omega)

lemma step_le (g : GraphData) (s : State) :
    (encState (step g s)).length ≤ (encState s).length + (2*(encGraphData g).length+6) := by
  have h := visit_le g (Transfer.first s.1.length (eligible g s)) s.2
  simp only [step,encState,length_encProd encBits (encList encNat),encBits_apply]
  split
  · simp only [Forest.erase,List.length_map,List.length_range]
    omega
  omega

theorem walk_time : ComputableInPolyTime walk (encProd encGraphData encBits) (encList encNat) := by
  have hg := fst encGraphData encBits
  have hs := snd encGraphData encBits
  have hb := unary_add' (unary_mul' (const 2) ((encoding_length encGraphData).comp hg)) (const 6)
  have hr := iterateWith_of_bounded_growth (step := step) hg (length_bits.comp hs)
    (hs.prod (const [0])) step_time hb.polyBounded (fun p s => step_le p.1 s)
  exact ite_decide (binary_lt' (const 0) hg.fst') hr.snd' (const [])

variable {n m : ℕ}

lemma mem_map {a : Fin n} {w : List (Fin n)} :
    a.val ∈ w.map Fin.val ↔ a ∈ w := by
  simp [Fin.val_inj]

lemma detour_eq (a b : Fin n) (w : List (Fin n)) :
    detour (a.val,b.val) (w.map Fin.val) = (PrizeAlgorithm.detour a b w).map Fin.val := by
  induction w with
  | nil => simp [detour,PrizeAlgorithm.detour]
  | cons v l ih =>
    by_cases hv : v = a
    · subst v
      simp [detour,PrizeAlgorithm.detour]
    by_cases hm : a ∈ l
    · simp [detour,PrizeAlgorithm.detour,Fin.val_inj,hv,Ne.symm hv,hm,
        mem_map] at ih ⊢
      exact ih
    simp [detour,PrizeAlgorithm.detour,Fin.val_inj,hv,Ne.symm hv,hm,mem_map] at ih ⊢
    exact ih

variable (G : Graph n m) (T : Label m) (w : List (Fin n))

lemma visit_eq (e : Fin m) :
    visit ((graph G).2.getD e.val (0,0)) (w.map Fin.val) =
      (PrizeAlgorithm.visit G e w).map Fin.val := by
  simp only [graph,lookup,visit,mem_map,PrizeAlgorithm.visit]
  split <;> apply detour_eq

lemma eligible_iff (e : Fin m) :
    eligible (graph G) (maskOf T,w.map Fin.val) e.val = true ↔
      e ∈ PrizeAlgorithm.available G T w := by
  simp only [eligible,graph,lookup,mask_lookup,Bool.and_eq_true,decide_eq_true_eq,
    PrizeAlgorithm.available,mem_filter,mem_map]

lemma available_iff :
    (List.range m).any (eligible (graph G) (maskOf T,w.map Fin.val)) = true ↔
      (PrizeAlgorithm.available G T w).Nonempty := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,List.mem_range.mp hi⟩,(eligible_iff G T w _).mp h⟩
  rintro ⟨e,he⟩
  exact ⟨e.val,List.mem_range.mpr e.isLt,(eligible_iff G T w _).mpr he⟩

lemma extend_eq (k : ℕ) :
    ((step (graph G))^[k] (maskOf T,w.map Fin.val)).2 =
      (PrizeAlgorithm.extend G k T w).map Fin.val := by
  induction k generalizing T w with
  | zero => rfl
  | succ k ih =>
    rw [PrizeAlgorithm.extend]
    by_cases h : (PrizeAlgorithm.available G T w).Nonempty
    · rw [dite_eq_left h,Function.iterate_succ_apply]
      have he := Transfer.first_eq _ h _ (eligible_iff G T w)
      have hs : step (graph G) (maskOf T,w.map Fin.val) =
          (maskOf (T.erase ((PrizeAlgorithm.available G T w).min' h)),
            (PrizeAlgorithm.visit G ((PrizeAlgorithm.available G T w).min' h) w).map Fin.val) := by
        simp only [step,mask_length,(available_iff G T w).mpr h,he,ite_true,Forest.erase_eq,visit_eq]
      rw [hs]
      apply ih
    have hs : step (graph G) (maskOf T,w.map Fin.val) = (maskOf T,w.map Fin.val) := by
      simp only [step,mask_length,available_iff,h,ite_false]
    rw [Function.iterate_fixed hs,dite_eq_right h]

theorem walk_eq : walk (graph G,maskOf T) = (PrizeAlgorithm.walk G T).map Fin.val := by
  change (if 0 < n then ((step (graph G))^[(maskOf T).length] (maskOf T,[0])).2 else []) = _
  rw [PrizeAlgorithm.walk,mask_length]
  by_cases h : 0 < n
  · rw [dite_eq_left h,ite_eq_left h]
    exact extend_eq G T [⟨0,h⟩] m
  rw [dite_eq_right h,ite_eq_right h,List.map_nil]

abbrev Token := ℕ × Bool
abbrev encToken := encProd encUnary encBool

def token (i : Ends m) : Token := (i.1.val,i.2)

lemma token_injective : Function.Injective (token (m := m)) := by
  rintro ⟨e,b⟩ ⟨f,c⟩
  simp [token,Fin.val_inj]

def tokens (k : ℕ) : List Token := (List.range k).flatMap fun i => [(i,false),(i,true)]

def test (g : GraphData) (O : List Bool) (v : ℕ) (t : Token) :=
  let e := g.2.getD t.1 (0,0)
  O.getD t.1 false && decide ((if t.2 then e.2 else e.1) = v)

def incident (g : GraphData) (O : List Bool) (v : ℕ) :=
  (tokens O.length).filter (test g O v)

def endpoints (g : GraphData) (O : List Bool) (w : List ℕ) :=
  (w.flatMap (incident g O)).reverse.dedup.reverse

theorem tokens_time : ComputableInPolyTime tokens encUnary (encList encToken) := by
  have hi := snd encUnary encUnary
  unfold tokens
  apply flatMapWithInput (unary_range' id')
  exact cons' (hi.prod (const false)) (cons' (hi.prod (const true)) (const []))

abbrev encIncident := encProd (encProd encGraphData encBits) encNat

theorem incident_time : ComputableInPolyTime (fun p => incident p.1.1 p.1.2 p.2)
    encIncident (encList encToken) := by
  have hx := fst encIncident encToken
  have ht := snd encIncident encToken
  have he := listGetDWithInput hx.fst'.fst'.snd' ht.fst' (0,0)
  have hv := ht.snd'.ite he.snd' he.fst'
  have ho := bitsGetDWithInput hx.fst'.snd' ht.fst' false
  unfold incident
  apply filterWithInput (tokens_time.comp
    (length_bits.comp (fst (encProd encGraphData encBits) encNat).snd'))
  exact bool_and' ho (hv.decide_eq' hx.snd')

abbrev encEndpoints := encProd (encProd encGraphData encBits) (encList encNat)

theorem endpoints_time : ComputableInPolyTime (fun p => endpoints p.1.1 p.1.2 p.2)
    encEndpoints (encList encToken) := by
  have hx := fst encEndpoints encNat
  have hv := snd encEndpoints encNat
  have hw := snd (encProd encGraphData encBits) (encList encNat)
  have hr := listReverse encToken
  have hl := flatMapWithInput (f := fun p : (GraphData × List Bool) × List ℕ => incident p.1.1 p.1.2) hw
    (incident_time.comp (hx.fst'.prod hv))
  exact hr.comp (ComputableInPolyTime.dedup (hr.comp hl))

lemma tokens_eq (k : ℕ) :
    tokens k = ((List.finRange k).flatMap fun e => [(e,false),(e,true)]).map token := by
  have hr : List.range k = (List.finRange k).map Fin.val := by
    apply List.ext_getElem (by simp)
    intros
    simp
  rw [tokens,hr,List.flatMap_map,List.map_flatMap]
  rfl

variable (O : Label m)

lemma incident_eq (v : Fin n) :
    incident (graph G) (maskOf O) v.val = (PrizeAlgorithm.incident G O v).map token := by
  rw [incident,mask_length,tokens_eq,List.filter_map]
  unfold PrizeAlgorithm.incident
  congr 2
  funext i
  simp only [Function.comp_apply,test,token,graph,lookup,mask_lookup,Graph.endpoint]
  apply Bool.eq_iff_iff.mpr
  split <;> simp [Fin.val_inj]

theorem endpoints_eq :
    endpoints (graph G) (maskOf O) (w.map Fin.val) =
      (PrizeAlgorithm.endpoints G w O).map token := by
  have h : (w.map Fin.val).flatMap (incident (graph G) (maskOf O)) =
      (w.flatMap (PrizeAlgorithm.incident G O)).map token := by
    simp only [List.flatMap_map,List.map_flatMap,incident_eq]
  simp only [endpoints,h,PrizeAlgorithm.endpoints,List.map_reverse,
    ← List.dedup_map_of_injective token_injective]

end ThinTrees.Runtime.PrizeWalk
