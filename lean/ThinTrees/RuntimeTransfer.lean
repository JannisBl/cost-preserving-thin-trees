module

public import ThinTrees.RuntimeFeasibility
public import ThinTrees.SigningTimeAssign

@[expose] public section

/-! # Transferring one graphic copy

Always take the least available edge label and the least feasible
recipient. A transfer preserves each mask length and decreases one
capacity. Consequently the encoded state never grows.
-/

namespace ThinTrees.Runtime.Transfer
open Turing.MultiTapeTM ComputableInPolyTime
open Rank Finset UnionRank PackingAlgorithm

def first (n : ℕ) (f : ℕ → Bool) := ((List.range n).filter f).headD 0

def edge (p : Packing) :=
  first p.2.2.2.2.length fun i => decide (0 < p.2.2.2.2.getD i 0)

def dec (v : List ℕ) (e : ℕ) :=
  (List.range v.length).map fun j => if j = e then v.getD j 0 - 1 else v.getD j 0

def put (l : List (List Bool)) (i e : ℕ) :=
  (List.range l.length).map fun j =>
    if j = i then Augmentation.proposal (l.getD j []) e else l.getD j []

def send (p : Packing) (i : ℕ) : Packing :=
  (p.1,p.2.1,p.2.2.1,put p.2.2.2.1 i (edge p),dec p.2.2.2.2 (edge p))

def raw (p : Packing) :=
  send p (first p.2.2.2.1.length fun i => packFeasible (send p i))

def step (p : Packing) :=
  if (encPacking (raw p)).length ≤ (encPacking p).length then raw p else p

theorem edge_time : ComputableInPolyTime edge encPacking encUnary := by
  have hv := (id' (encIn := encPacking)).snd'.snd'.snd'.snd'
  have hx := fst encPacking encUnary
  have hi := snd encPacking encUnary
  unfold edge first
  apply (headD (encL := encList encUnary) 0).comp
  apply filterWithInput (unary_range' hv.length_list')
  exact binary_lt' (const 0) (listGetDWithInput (hv.comp hx) hi 0)

theorem dec_time : ComputableInPolyTime (fun p : List ℕ × ℕ => dec p.1 p.2)
    (encProd (encList encNat) encUnary) (encList encNat) := by
  have hx := fst (encProd (encList encNat) encUnary) encUnary
  have hj := snd (encProd (encList encNat) encUnary) encUnary
  have hv := listGetDWithInput hx.fst' hj 0
  unfold dec
  apply listTabulate (fst (encList encNat) encUnary).length_list'
  exact ite_decide (hj.decide_eq' hx.snd') (binary_sub' hv (const 1)) hv

abbrev encPut := encProd (encList encBits) (encProd encUnary encUnary)

theorem put_time : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ =>
    put p.1 p.2.1 p.2.2) encPut (encList encBits) := by
  have hx := fst encPut encUnary
  have hj := snd encPut encUnary
  have hv := listGetDWithInput hx.fst' hj []
  unfold put
  apply listTabulate (fst (encList encBits) (encProd encUnary encUnary)).length_list'
  exact ite_decide (hj.decide_eq' hx.snd'.fst')
    (Augmentation.proposal_time.comp (hv.prod hx.snd'.snd')) hv

theorem send_time : ComputableInPolyTime (fun p : Packing × ℕ => send p.1 p.2)
    (encProd encPacking encUnary) encPacking := by
  have hx := fst encPacking encUnary
  have hi := snd encPacking encUnary
  have he := edge_time.comp hx
  have hu := put_time.comp (hx.snd'.snd'.snd'.fst'.prod (hi.prod he))
  have hc := dec_time.comp (hx.snd'.snd'.snd'.snd'.prod he)
  exact hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod (hu.prod hc)))

theorem raw_time : ComputableInPolyTime raw encPacking encPacking := by
  have hl := (id' (encIn := encPacking)).snd'.snd'.snd'.fst'
  have hs := filterWithInput (test := fun p i => packFeasible (send p i))
    (unary_range' hl.length_list') (packFeasible_time.comp send_time)
  exact send_time.comp (id'.prod ((headD 0).comp hs))

theorem step_time : ComputableInPolyTime step encPacking encPacking := by
  have hl := encoding_length encPacking
  exact ite_decide (unary_le' (hl.comp raw_time) hl) raw_time id'

theorem step_le (p : Packing) : (encPacking (step p)).length ≤ (encPacking p).length := by
  unfold step
  split <;> first | assumption | exact le_rfl

variable {n m b R C q : ℕ} {H : Graph (n+1) m} {V : Family m b} {c : Fin m → ℕ}

lemma first_eq (S : Finset (Fin m)) (h : S.Nonempty) (f : ℕ → Bool)
    (hf : ∀ i : Fin m, f i.val = true ↔ i ∈ S) :
    first m f = (S.min' h).val := by
  let e := S.min' h
  have he : e.val ∈ (List.range m).filter f :=
    List.mem_filter.mpr ⟨List.mem_range.mpr e.isLt,(hf e).mpr (min'_mem _ _)⟩
  have hs := List.pairwise_lt_range (n := m) |>.filter f
  unfold first
  generalize hl : (List.range m).filter f = l at *
  cases l with
  | nil => contradiction
  | cons x l =>
    have hx := hl.symm ▸ (List.mem_cons_self (a := x) (l := l))
    obtain ⟨hh,hf'⟩ := List.mem_filter.mp hx
    let i : Fin m := ⟨x,List.mem_range.mp hh⟩
    have h₁ : e.val ≤ x := min'_le S i ((hf i).mp hf')
    have h₂ : x ≤ e.val := by
      rcases List.mem_cons.mp he with he|he
      · exact he.ge
      exact ((List.pairwise_cons.mp hs).1 _ he).le
    exact Nat.le_antisymm h₂ h₁

lemma edge_eq (h : (remaining c).Nonempty) :
    edge (instanceOf H R C V c) = ((remaining c).min' h).val := by
  simp only [edge,instanceOf,List.length_ofFn]
  apply first_eq _ h
  intro i
  simp [remaining]

lemma dec_eq (e : Fin m) : dec (List.ofFn c) e.val = List.ofFn (takeOne c e) := by
  simp only [dec,List.length_ofFn,tabulate_eq,lookup,Fin.val_inj]
  apply congrArg List.ofFn
  funext j
  by_cases hj : j = e
  · subst j; simp [takeOne]
  simp [takeOne,hj]

lemma put_eq (i : Fin b) (e : Fin m) :
    put (List.ofFn fun j => maskOf (V j)) i.val e.val =
      List.ofFn fun j => maskOf (push V i e j) := by
  simp only [put,List.length_ofFn,tabulate_eq,lookup,Fin.val_inj,Augmentation.proposal_mask]
  apply congrArg List.ofFn
  funext j
  by_cases hj : j = i
  · subst j; simp [push]
  simp [push,hj]

lemma send_eq (h : (remaining c).Nonempty) (i : Fin b) :
    let e := (remaining c).min' h
    send (instanceOf H R C V c) i.val = instanceOf H R C (push V i e) (takeOne c e) := by
  simp only [send,edge_eq h]
  simp only [instanceOf,dec_eq,put_eq]

lemma length_le (i : Fin b) (e : Fin m) :
    (encPacking (instanceOf H R C (push V i e) (takeOne c e))).length ≤
      (encPacking (instanceOf H R C V c)).length := by
  simp only [instanceOf,encPacking,length_encProd,length_encList,List.map_ofFn,
    Function.comp_def,encBits_apply,mask_length,List.sum_ofFn]
  repeat' apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  have h := length_encNat_mono (show takeOne c e j ≤ c j by
    by_cases he : j = e
    · subst j; simp [takeOne]
    simp [takeOne,he])
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

variable (o : Optimizer m R C q)

lemma step_eq (hg : H.trees.Nonempty) (hb : b ≤ R) (hc : ∀ i, c i ≤ C)
    (h : (remaining c).Nonempty) (hs : (choices o H V c ((remaining c).min' h)).Nonempty) :
    let e := (remaining c).min' h
    let i := (choices o H V c e).min' hs
    step (instanceOf H R C V c) = instanceOf H R C (push V i e) (takeOne c e) := by
  let e := (remaining c).min' h
  let i := (choices o H V c e).min' hs
  have he : raw (instanceOf H R C V c) = instanceOf H R C (push V i e) (takeOne c e) := by
    unfold raw
    rw [show (instanceOf H R C V c).2.2.2.1.length = b from List.length_ofFn]
    suffices hi : first b (fun j => packFeasible (send (instanceOf H R C V c) j)) = i.val by
      rw [hi]; exact send_eq h i
    apply first_eq _ hs
    intro j
    rw [send_eq h j]
    simp only [choices,mem_filter,mem_univ,true_and]
    exact (packing_feasibility.2 H hg _ _ hb (take_bound hc e)).trans
      (feasible_iff o hg hb (take_bound hc e)).symm
  simp only [step,he,ite_eq_left (length_le i e),e,i]

theorem fill_eq (hg : H.trees.Nonempty) (hb : b ≤ R) (hb' : 0 < b)
    (k : ℕ) (hc : ∀ i, c i ≤ C) (hk : ∑ i, c i = k) (h : Good H.trees V c n) :
    (step^[k] (instanceOf H R C V c)).2.2.2.1 =
      List.ofFn fun i => maskOf ((fill o H k V c).1 i) := by
  induction k generalizing V c with
  | zero => rfl
  | succ k ih =>
    have hn : (remaining c).Nonempty := by
      by_contra hh
      have hz : ∀ i, c i = 0 := fun i => Nat.eq_zero_of_not_pos fun h =>
        hh ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simp [hz] at hk
    let e := (remaining c).min' hn
    have he : 0 < c e := (mem_filter.mp (min'_mem _ hn)).2
    have hc' := take_bound hc e
    have hs : (choices o H V c e).Nonempty := by
      obtain ⟨i,hi⟩ := transfer hg H.trees_exchange h hb' he
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(feasible_iff o hg hb hc').mpr hi⟩⟩
    let i := (choices o H V c e).min' hs
    have hi : i ∈ choices o H V c e := min'_mem _ _
    have hn' := (feasible_iff o hg hb hc').mp (mem_filter.mp hi).2
    have hk' : ∑ j, takeOne c e j = k := Nat.succ.inj ((take_sum he).trans hk)
    rw [Function.iterate_succ_apply,step_eq o hg hb hc hn hs]
    have hs' : (choices o H V c ((remaining c).min' hn)).Nonempty := hs
    simp only [fill,dite_eq_left hn,dite_eq_left hs']
    exact ih hc' hk' hn'

end ThinTrees.Runtime.Transfer
