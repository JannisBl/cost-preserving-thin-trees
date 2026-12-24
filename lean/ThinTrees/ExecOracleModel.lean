module

public import ThinTrees.RuntimeMoveLoop

@[expose] public section

/-! # Adaptive binary queries on a deterministic multitape machine

A transcript contains the affirmative answers and all keys already queried.
A simulation answers unknown keys negatively and records its queries in order.
Its first unknown key must occur on the real computation path. If no key is
unknown, the simulated answer is exact. The size of the entire query log is
bounded in terms of the original input, uniformly over all Boolean oracles.
This formulation supports composition and iteration, and gives an actual
next-query machine rather than requiring the oracle to be computable.
-/

namespace ThinTrees.ExecOracle
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Word := List Bool
abbrev Test := Word → Bool
abbrev Log := List Word
abbrev encLog := encList encBits
abbrev History := Log × Log
abbrev encHistory := encProd encLog encLog

def read (t : History) (w : Word) := decide (w ∈ t.1)
def Correct (t : History) (o : Test) := ∀ w ∈ t.2, read t w = o w
def miss (t : History) (l : Log) := l.find? (fun w => decide (w ∉ t.2))

variable {A B C : Type} {ea : A ↪ Word} {eb : B ↪ Word} {ec : C ↪ Word}
  {f : Test → A → B} {g : Test → B → C} {h : Test → A → C}

structure Valid (t : History) (u v : A) (l r : Log) : Prop where
  done : miss t l = none → u = v
  ask : ∀ w, miss t l = some w → w ∈ r

theorem Valid.thenDo {t : History} {u v : A} {y z : B} {l r s q : Log}
    (hf : Valid t u v l r) (hg : u = v → Valid t y z s q) :
    Valid t y z (l ++ s) (r ++ q) := by
  have hm : miss t (l ++ s) = (miss t l).or (miss t s) := List.find?_append
  cases hl : miss t l with
  | none =>
    rw [hl] at hm
    have h := hg (hf.done hl)
    exact ⟨fun he => h.done (hm.symm.trans he),
      fun w he => List.mem_append_right _ (h.ask w (hm.symm.trans he))⟩
  | some w =>
    rw [hl] at hm
    exact ⟨fun he => by simp [hm,Option.or] at he,
      fun v he => List.mem_append_left _ (hf.ask v (hl.trans (hm.symm.trans he)))⟩

def size (e : A ↪ Word) (x : Test × A) := (e x.2).length

/-- Uniform deterministic polynomial time relative to one Boolean oracle. -/
def Relative (f : Test → A → B) (ea : A ↪ Word) (eb : B ↪ Word) : Prop :=
  ∃ trace : Test → A → Log,
    ComputableInPolyTime (fun p : History × A => (f (read p.1) p.2,trace (read p.1) p.2))
      (encProd encHistory ea) (encProd eb encLog) ∧
    (∀ t o, Correct t o → ∀ x, Valid t (f (read t) x) (f o x)
      (trace (read t) x) (trace o x)) ∧
    PolyBounded (size ea) (fun x => (eb (f x.1 x.2)).length) ∧
    PolyBounded (size ea) (fun x => (encLog (trace x.1 x.2)).length)

lemma log_append (l r : Log) : (encLog (l ++ r)).length =
    (encLog l).length + (encLog r).length := by
  rw [encLog,encList_append,List.length_append]

lemma log_single (w : Word) : (encLog [w]).length = 2 * w.length + 1 := by
  simp [encLog]

theorem majorant {α : Type} {n l : α → ℕ} (h : PolyBounded n l) :
    ∃ p, Time.Poly p ∧ ∀ x, l x ≤ p (n x) := by
  obtain ⟨p,hp,hl⟩ := h
  obtain ⟨c,d,h⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
  exact ⟨_,(Time.Poly.const c).mul ((Time.Poly.id.add (.const 1)).pow d),
    fun x => (hl x).trans (h _)⟩

theorem liftBound {u : A → ℕ} (h : PolyBounded (fun x => (ea x).length) u) :
    PolyBounded (size ea) (fun z => u z.2) := h.comp (g := Prod.snd) .self

namespace Relative

theorem pure {u : A → B} (hu : ComputableInPolyTime u ea eb) :
    Relative (fun _ => u) ea eb := by
  refine ⟨fun _ _ => [], (hu.comp (snd _ _)).prod (const []), ?_,
    liftBound hu.polyBounded_length, PolyBounded.const _⟩
  exact fun t o _ x => ⟨fun _ => rfl, by simp [miss]⟩

theorem gate : Relative (fun o w => o w) encBits encBool := by
  have hx := snd encHistory encBits
  have ht := fst encHistory encBits
  refine ⟨fun _ w => [w], (decide_mem ht.fst' hx).prod (replicate (const 1) hx), ?_, ?_, ?_⟩
  · intro t o h w
    constructor
    · intro hn
      exact h w (by simpa [miss] using hn)
    · intro v hv
      exact List.mem_of_find?_eq_some hv
  · exact (PolyBounded.const 1).mono (by simp)
  · exact (((PolyBounded.const 2).mul .self).add (.const 1)).mono
      (fun x => (log_single _).le)

theorem comp (hg : Relative g eb ec) (hf : Relative f ea eb) :
    Relative (fun o x => g o (f o x)) ea ec := by
  obtain ⟨u,hu,vu,hf,bu⟩ := hf
  obtain ⟨v,hv,vv,hg,bv⟩ := hg
  have ht := hv.comp ((fst encHistory ea).prod hu.fst')
  refine ⟨fun o x => u o x ++ v o (f o x), ht.fst'.prod (listAppend' hu.snd' ht.snd'),
    ?_, hg.comp (g := fun p : Test × A => (p.1,f p.1 p.2)) hf, ?_⟩
  · intro t o h x
    apply (vu t o h x).thenDo
    intro he
    dsimp only
    rw [he]
    exact vv t o h _
  · exact (bu.add (bv.comp (g := fun p : Test × A => (p.1,f p.1 p.2)) hf)).mono
      (fun _ => (log_append _ _).le)

theorem pre {u : A → B} (hg : Relative g eb ec) (hu : ComputableInPolyTime u ea eb) :
    Relative (fun o x => g o (u x)) ea ec := hg.comp (pure hu)

theorem post {u : B → C} (hf : Relative f ea eb) (hu : ComputableInPolyTime u eb ec) :
    Relative (fun o x => u (f o x)) ea ec := (pure hu).comp hf

theorem prod (hf : Relative f ea eb) (hh : Relative h ea ec) :
    Relative (fun o x => (f o x,h o x)) ea (encProd eb ec) := by
  obtain ⟨u,hu,vu,hf,bu⟩ := hf
  obtain ⟨v,hv,vv,hh,bv⟩ := hh
  refine ⟨fun o x => u o x ++ v o x, (hu.fst'.prod hv.fst').prod (listAppend' hu.snd' hv.snd'),
    ?_, ?_, (bu.add bv).mono (fun _ => (log_append _ _).le)⟩
  · intro t o k x
    apply (vu t o k x).thenDo
    exact fun he => ⟨fun hn => Prod.ext he ((vv t o k x).done hn), (vv t o k x).ask⟩
  · exact ((((PolyBounded.const 2).mul hf).add (.const 1)).add hh).mono
      (fun _ => (length_encProd _ _ _).le)

theorem fst' {u : Test → A → B × C} (hu : Relative u ea (encProd eb ec)) :
    Relative (fun o x => (u o x).1) ea eb := hu.post (fst _ _)
theorem snd' {u : Test → A → B × C} (hu : Relative u ea (encProd eb ec)) :
    Relative (fun o x => (u o x).2) ea ec := hu.post (snd _ _)

theorem length_bound (hf : Relative f ea eb) :
    PolyBounded (size ea) (fun x => (eb (f x.1 x.2)).length) := by
  obtain ⟨_,_,_,b,_⟩ := hf
  exact b

end Relative
end ThinTrees.ExecOracle
