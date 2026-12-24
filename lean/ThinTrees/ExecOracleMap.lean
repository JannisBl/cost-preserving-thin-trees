module

public import ThinTrees.ExecOracleLoop

@[expose] public section

/-! # List operations with an adaptive oracle -/

namespace ThinTrees.ExecOracle.Relative
open Turing.MultiTapeTM ComputableInPolyTime

variable {X A B : Type} {ex : X ↪ Word} {ea : A ↪ Word} {eb : B ↪ Word}
  {list : X → List A}

theorem mapWithInput {f : Test → X → A → B}
    (hl : ComputableInPolyTime list ex (encList ea))
    (hf : Relative (fun o (p : X × A) => f o p.1 p.2) (encProd ex ea) eb) :
    Relative (fun o x => (list x).map (f o x)) ex (encList eb) := by
  let step (o : Test) (x : X) (l : List B) (a : A) := l ++ [f o x a]
  have he (o : Test) (x : X) (l : List A) :
      l.foldl (step o x) [] = l.map (f o x) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      simp only [List.foldl_append,ih,List.map_append,List.foldl_cons,List.foldl_nil,
        List.map_cons,List.map_nil,step]
  have hx := fst (encProd ex (encList eb)) ea
  have hval := (hf.pre (hx.fst'.prod (snd _ _))).post (replicate (const 1) id')
  have hs := ((Relative.pure hx.snd').prod hval).post (listAppend eb)
  obtain ⟨p,hp,hp'⟩ := majorant hf.length_bound
  let width (x : X) := 2 * (ex x).length + 1 + (encList ea (list x)).length
  have hw : PolyBounded (fun x => (ex x).length) width :=
    (((PolyBounded.const 2).mul .self).add (.const 1)).add hl.polyBounded_length
  have hc := hl.length_list'.polyBounded.mul (((PolyBounded.const 2).mul
    (PolyBounded.comp (g := width) (size' := id) (v := p)
      ⟨p,hp.bounded,fun _ => le_rfl⟩ hw)).add (.const 1))
  have hbound (o : Test) (x : X) (i : ℕ) (_ : i ≤ (list x).length) :
      (encList eb (((list x).take i).foldl (step o x) [])).length ≤
        (list x).length * (2 * p (width x) + 1) := by
    rw [he]
    refine length_encList_le_mul eb (by simp) ?_
    intro b h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have hl := SizedListEncoding.length_elem_le (encA := ea) (encL := encList ea)
      (list x) a (List.mem_of_mem_take ha)
    exact (hp' (o,x,a)).trans (hp.mono (by simp only [size,length_encProd,width]; omega))
  simpa only [he] using foldWith (step := step) hl (const []) hs hc hbound

theorem findWithInput {test : Test → X → A → Bool}
    (hl : ComputableInPolyTime list ex (encList ea))
    (ht : Relative (fun o (p : X × A) => test o p.1 p.2) (encProd ex ea) encBool) :
    Relative (fun o x => (list x).find? (test o x)) ex (encSilentOption ea) := by
  let pair (o : Test) (x : X) (a : A) := (a,test o x a)
  have he (o : Test) (x : X) (l : List A) :
      (((l.map (pair o x)).find? Prod.snd).map Prod.fst) = l.find? (test o x) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.find?_cons,pair]
      split
      · rfl
      exact ih
  have hq := mapWithInput (f := pair) hl ((Relative.pure (snd ex ea)).prod ht)
  have hr := Turing.MultiTapeTM.ComputableInPolyTime.findWithInput
    (test := fun _ => Prod.snd) (id' (encIn := encList (encProd ea encBool)))
    (snd _ _).snd'
  have hm := optionElimWithInput (body := fun _ (t : A × Bool) => some t.1)
    hr (const (encOut := encSilentOption ea) none)
    (by exact (optionSome ea).comp (snd _ _).fst')
  have h := hq.post hm
  have haux (x : Option (A × Bool)) :
      x.elim none (fun t => some t.1) = x.map Prod.fst := by cases x <;> rfl
  simpa only [haux,he] using h

end ThinTrees.ExecOracle.Relative
