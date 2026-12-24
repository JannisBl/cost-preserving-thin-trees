module

public import ThinTrees.ExecOracleModel

@[expose] public section

/-! # Bounded loops with an adaptive oracle

The log records even repeated requests. At each iteration the input to the
body consists only of the parameter, the state and one list element. The log
is appended separately, so its size never enters the body's polynomial. -/

namespace ThinTrees.ExecOracle.Relative
open Turing.MultiTapeTM ComputableInPolyTime

variable {X A B : Type} {ex : X ↪ Word} {ea : A ↪ Word} {eb : B ↪ Word}
  {list : X → List A} {init : X → B} {bound count : X → ℕ}

theorem foldWith {step : Test → X → B → A → B}
    (hl : ComputableInPolyTime list ex (encList ea))
    (hi : ComputableInPolyTime init ex eb)
    (hs : Relative (fun o (p : (X × B) × A) => step o p.1.1 p.1.2 p.2)
      (encProd (encProd ex eb) ea) eb)
    (hb : PolyBounded (fun x => (ex x).length) bound)
    (hstates : ∀ o x i, i ≤ (list x).length →
      (eb (((list x).take i).foldl (step o x) (init x))).length ≤ bound x) :
    Relative (fun o x => (list x).foldl (step o x) (init x)) ex eb := by
  obtain ⟨q,hq,vq,_,bq⟩ := hs
  obtain ⟨p,hp,hp'⟩ := majorant bq
  let advance (o : Test) (x : X) (s : B × Log) (a : A) :=
    (step o x s.1 a, s.2 ++ q o ((x,s.1),a))
  let acc (o : Test) (x : X) (l : List A) := l.foldl (advance o x) (init x,[])
  have project (o : Test) (x : X) (l : List A) :
      (acc o x l).1 = l.foldl (step o x) (init x) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      change ((l ++ [a]).foldl (advance o x) (init x,[])).1 = _
      rw [List.foldl_append,List.foldl_append]
      exact congrArg (fun b => step o x b a) ih
  have valid (t : History) (o : Test) (h : Correct t o) (x : X) (l : List A) :
      Valid t (acc (read t) x l).1 (acc o x l).1 (acc (read t) x l).2 (acc o x l).2 := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨fun _ => rfl, fun w hw => by simp [acc,miss] at hw⟩
    | append_singleton l a ih =>
      simp only [acc,List.foldl_append,List.foldl_cons,List.foldl_nil,advance] at ih ⊢
      apply ih.thenDo
      intro he
      rw [he]
      exact vq t o h ((x,(acc o x l).1),a)
  let width (x : X) := 2 * (2 * (ex x).length + 1 + bound x) + 1 + (encList ea (list x)).length
  let cap (x : X) := (list x).length * p (width x)
  have hw : PolyBounded (fun x => (ex x).length) width :=
    ((((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul .self).add (.const 1)).add hb)).add
      (.const 1)).add hl.polyBounded_length)
  have hc : PolyBounded (fun x => (ex x).length) cap :=
    hl.length_list'.polyBounded.mul (PolyBounded.comp (g := width)
      (size' := id) (v := p) ⟨p,hp.bounded,fun _ => le_rfl⟩ hw)
  have logs (o : Test) (x : X) (i : ℕ) (hi : i ≤ (list x).length) :
      (encLog (acc o x ((list x).take i)).2).length ≤ i * p (width x) := by
    induction i with
    | zero => simp [acc,encLog]
    | succ i ih =>
      have hlt : i < (list x).length := hi
      have hq := hp' (o, (x,(acc o x ((list x).take i)).1), (list x)[i])
      have hlen := hstates o x i hlt.le
      have ha := SizedListEncoding.length_elem_le (encA := ea) (encL := encList ea)
        (list x) (list x)[i] (List.getElem_mem _)
      have hq' := hq.trans (hp.mono (show _ ≤ width x from by
        simp only [size,length_encProd,project,width]
        omega))
      rw [List.take_add_one,List.getElem?_eq_getElem hlt,Option.toList_some,Nat.succ_mul]
      change (encLog (((_ ++ [_]).foldl (advance o x) (init x,[])).2)).length ≤ _
      rw [List.foldl_append]
      exact (log_append _ _).le.trans (Nat.add_le_add (ih hlt.le) hq')
  have limit (o : Test) (x : X) (i : ℕ) (hi : i ≤ (list x).length) :
      (encLog (acc o x ((list x).take i)).2).length ≤ cap x :=
    (logs o x i hi).trans (Nat.mul_le_mul_right _ hi)
  refine ⟨fun o x => (acc o x (list x)).2, ?_, ?_, ?_, ?_⟩
  · have hst := fst (encProd (encProd encHistory ex) (encProd eb encLog)) ea
    have hbody := hq.comp (hst.fst'.fst'.prod
      ((hst.fst'.snd'.prod hst.snd'.fst').prod (snd _ _)))
    have hstep := hbody.fst'.prod (listAppend' hst.snd'.snd' hbody.snd')
    have hb' := (((PolyBounded.const 2).mul hb).add (.const 1)).add hc
    have hloop := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith
      (step := fun r : History × X => advance (read r.1) r.2)
      id' (hl.comp (snd encHistory ex)) ((hi.comp (snd _ _)).prod (const [])) hstep
      (hb'.comp (g := Prod.snd) (snd encHistory ex).polyBounded_length)
      (fun r i hi => by
        rw [length_encProd]
        exact Nat.add_le_add (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 ((project _ _ _).symm ▸ hstates (read r.1) r.2 i hi)) 1)
          (limit _ _ _ hi))
    have he (o : Test) (x : X) :
        ((list x).foldl (step o x) (init x),(acc o x (list x)).2) = acc o x (list x) :=
      Prod.ext (project _ _ _).symm rfl
    simp only [he]
    exact hloop
  · intro t o h x
    simpa only [project] using valid t o h x (list x)
  · exact (liftBound hb).mono (fun z => by
      simpa using hstates z.1 z.2 (list z.2).length le_rfl)
  · exact (liftBound hc).mono (fun z => by
      simpa using limit z.1 z.2 (list z.2).length le_rfl)

theorem iterateWith {step : Test → X → B → B}
    (hc : ComputableInPolyTime count ex encUnary)
    (hi : ComputableInPolyTime init ex eb)
    (hs : Relative (fun o (p : X × B) => step o p.1 p.2) (encProd ex eb) eb)
    (hb : PolyBounded (fun x => (ex x).length) bound)
    (hstates : ∀ o x i, i ≤ count x → (eb ((step o x)^[i] (init x))).length ≤ bound x) :
    Relative (fun o x => (step o x)^[count x] (init x)) ex eb := by
  have h := foldWith (step := fun o x b (_ : Bool) => step o x b)
    (replicate hc (const (encOut := encBool) false)) hi (hs.pre (fst _ _)) hb
    (fun o x i _ => by
      rw [List.foldl_const,List.length_take,List.length_replicate]
      exact hstates _ _ _ (min_le_right _ _))
  simpa only [List.foldl_const,List.length_replicate] using h

theorem nonincreasing {step : Test → X → B → B}
    (hc : ComputableInPolyTime count ex encUnary)
    (hi : ComputableInPolyTime init ex eb)
    (hs : Relative (fun o (p : X × B) => step o p.1 p.2) (encProd ex eb) eb)
    (hsize : ∀ o x b, (eb (step o x b)).length ≤ (eb b).length) :
    Relative (fun o x => (step o x)^[count x] (init x)) ex eb := by
  apply iterateWith hc hi hs hi.polyBounded_length
  intro o x i hi
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (hsize o x _).trans (ih (by omega))

end ThinTrees.ExecOracle.Relative
