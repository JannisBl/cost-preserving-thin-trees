module

public import ThinTrees.RuntimePacking
public import ThinTrees.SiteTailsAt

@[expose] public section

/-! # Maximum forest union on a quotient

A sparse site can have fewer than t spanning trees. Compute the actual
attainable target by minimizing the rank objective. Each transfer uses
this target, and each record has unit capacity. The final greedy scans
give the exact parts used by the mathematical partition routine.
-/

namespace ThinTrees.Runtime.Deletion.Partition
open Turing.MultiTapeTM ComputableInPolyTime
open Rank Finset UnionRank PackingAlgorithm
open MoveSearch.SFM (queries)

def optimum (p : Packing) : ℤ :=
  let m := p.2.2.2.2.length
  minValue m ((p.2.1+p.2.2.1)*m) (fun s => packValue (p.1,p.2.2.2.1,p.2.2.2.2,s))

def raw (z : ℤ) (p : Packing) :=
  Transfer.send p (Transfer.first p.2.2.2.1.length fun i => decide (z ≤ optimum (Transfer.send p i)))

def step (z : ℤ) (p : Packing) :=
  if (encPacking (raw z p)).length ≤ (encPacking p).length then raw z p else p

abbrev Args := GraphData × ℕ
abbrev encArgs := encProd encGraphData encUnary

def start (a : Args) : Packing :=
  let m := a.1.2.length
  (a.1,a.2,1,List.replicate a.2 (List.replicate m false),List.replicate m 1)

def solve (a : Args) :=
  let p := start a
  let q := (step (optimum p))^[a.1.2.length] p
  q.2.2.2.1.map fun I => Rank.greedy forest ((a.1,[]),I)

def optimizer (m t : ℕ) : Optimizer m t 1 (queries (m+((t+1)*m).size+1)) :=
  ⟨_,exact_minimizer m _,none⟩

variable {n m t : ℕ} {G : Graph (n+1) m} {V : Family m t} {c : Fin m → ℕ}

theorem optimum_eq (G : Graph (n+1) m) (hg : G.trees.Nonempty) (V : Family m t) (c : Fin m → ℕ) :
    optimum (instanceOf G t 1 V c) = (Partial.target (optimizer m t) G V c : ℤ) := by
  have h := packing_oracle.2 G hg V c
  have hh := minValue_eq ((t+1)*m)
    (f := fun s => packValue (graph G,List.ofFn (fun i => maskOf (V i)),List.ofFn c,s)) h
  simp only [optimum,instanceOf,List.length_ofFn,hh,Partial.target_eq _ hg]
  exact objective_eq hg _

theorem step_eq {z : ℕ} (hg : G.trees.Nonempty)
    (h : (remaining c).Nonempty)
    (hs : (Partial.options (optimizer m t) G z V c ((remaining c).min' h)).Nonempty) :
    let e := (remaining c).min' h
    let i := (Partial.options (optimizer m t) G z V c e).min' hs
    step z (instanceOf G t 1 V c) = instanceOf G t 1 (push V i e) (takeOne c e) := by
  let e := (remaining c).min' h
  let i := (Partial.options (optimizer m t) G z V c e).min' hs
  have he : raw z (instanceOf G t 1 V c) = instanceOf G t 1 (push V i e) (takeOne c e) := by
    unfold raw
    rw [show (instanceOf G t 1 V c).2.2.2.1.length = t from List.length_ofFn]
    suffices hi : Transfer.first t (fun j =>
        decide ((z:ℤ) ≤ optimum (Transfer.send (instanceOf G t 1 V c) j))) = i.val by
      rw [hi]; exact Transfer.send_eq h i
    apply Transfer.first_eq _ hs
    intro j
    rw [Transfer.send_eq h j,optimum_eq G hg]
    simp [Partial.options]
  simp only [step,he,ite_eq_left (Transfer.length_le i e),e,i]

theorem fill_eq {z : ℕ} (hg : G.trees.Nonempty) (ht : 0 < t)
    (k : ℕ) (hc : ∀ i, c i ≤ 1) (hk : ∑ i, c i = k) (h : AtLeast G.trees V c z) :
    ((step z)^[k] (instanceOf G t 1 V c)).2.2.2.1 =
      List.ofFn fun i => maskOf ((Partial.fill (optimizer m t) G z k V c).1 i) := by
  induction k generalizing V c with
  | zero => rfl
  | succ k ih =>
    have hn : (remaining c).Nonempty := by
      by_contra hh
      have hz : c = 0 := by
        ext i
        exact Nat.eq_zero_of_not_pos fun h => hh ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simp [hz] at hk
    let e := (remaining c).min' hn
    have he : 0 < c e := (mem_filter.mp (min'_mem _ hn)).2
    have hc' := take_bound hc e
    have hs : (Partial.options (optimizer m t) G z V c e).Nonempty := by
      obtain ⟨i,hi⟩ := transfer_to hg G.trees_exchange h ht he
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(Partial.target_iff _ hg le_rfl hc').mpr hi⟩⟩
    let i := (Partial.options (optimizer m t) G z V c e).min' hs
    have hi : i ∈ Partial.options (optimizer m t) G z V c e := min'_mem _ _
    have hn' := (Partial.target_iff (optimizer m t) hg le_rfl hc').mp (mem_filter.mp hi).2
    have hk' : ∑ j, takeOne c e j = k := Nat.succ.inj ((take_sum he).trans hk)
    rw [Function.iterate_succ_apply,step_eq hg hn hs]
    have hs' : (Partial.options (optimizer m t) G z V c ((remaining c).min' hn)).Nonempty := hs
    simp only [Partial.fill,dite_eq_left hn,dite_eq_left hs']
    exact ih hc' hk' hn'

theorem start_eq (G : Graph (n+1) m) (t : ℕ) :
    start (graph G,t) = instanceOf G t 1 (empty m t) (mark univ) := by
  have h : mark (univ : Finset (Fin m)) = fun _ => 1 := by ext; simp [mark]
  simp [start,instanceOf,graph,empty,maskOf,List.ofFn_const,h]

theorem solve_eq (hg : G.trees.Nonempty) (ht : 0 < t) :
    solve (graph G,t) = List.ofFn fun i =>
      maskOf ((Partial.pack (optimizer m t) G t (mark univ)).1 i) := by
  have hc (i : Fin m) : mark univ i ≤ 1 := by simp [mark]
  have hk : ∑ i : Fin m, mark univ i = m := by simp [mark]
  have h := (Partial.target_iff (optimizer m t) (U := empty m t) hg le_rfl hc).mp le_rfl
  have hm : (graph G).2.length = m := List.length_ofFn
  simp only [solve,start_eq,optimum_eq G hg,hm,fill_eq hg ht _ hc hk h,
    List.map_ofFn,Function.comp_def,extract_eq hg]
  change _ = List.ofFn fun i =>
    maskOf ((Partial.byTransfer (optimizer m t) G t (mark univ)).1 i)
  rw [Partial.byTransfer,hk]

end ThinTrees.Runtime.Deletion.Partition
