module

public import ThinTrees.RuntimeDeletionJudge
public import ThinTrees.ClassVerdict

@[expose] public section

/-! # Rational ball tests and local demand checks

Enumerate every center, radius witnessed by a vertex, quotient and
orientation. On each such job compute the two pure shores and test them
in the quotient. If no ball splits, inspect the selected demand on every
site in index order. The split output includes its site index.
-/

namespace ThinTrees.Runtime.Deletion.Visit
open Site DenseLP
open Turing.MultiTapeTM ComputableInPolyTime
open LeafLP (Order)
open Round (ids ids_range mem_ids)
open DenseLP.Binary (encVec)

abbrev Bags := List (List ℕ)
abbrev Entry := Args × Bags
abbrev Batch := List (List ℚ) × List Entry
abbrev Job := ℕ × ℕ × ℕ × Bool
abbrev Out := List (Bool × ℕ × List ℕ × List ℕ)

abbrev encBags := encList encIds
abbrev encEntry := encProd encArgs encBags
abbrev encBatch := encProd (encList encVec) (encList encEntry)
abbrev encJob := encProd encUnary (encProd encUnary (encProd encUnary encBool))
abbrev encOut := encList (encProd encBool (encProd encUnary (encProd encIds encIds)))

def stopped : Out := [(false,0,[],[])]
def found (i : ℕ) (u w : List ℕ) : Out := [(true,i,u,w)]

def jobs (x : Batch) : List Job :=
  let vs := List.range x.1.length
  vs.product (vs.product ((List.range x.2.length).product [false,true]))

def pure (bags : Bags) (d : List ℚ) (r : ℚ) (b : Bool) :=
  (List.range bags.length).filter fun i =>
    (bags.getD i []).all fun j => decide (decide (d.getD j 0 ≤ r) = b)

def ball (x : Batch) (j : Job) : Out :=
  let d := x.1.getD j.1 []
  let r := d.getD j.2.1 0
  let z := x.2.getD j.2.2.1 default
  let u := pure z.2 d r j.2.2.2
  let w := pure z.2 d r (!j.2.2.2)
  if Guard.valid z.1.1 z.1.2.1 u w then found j.2.2.1 u w else []

def inspect (B : Machine) (x : Batch) (i : ℕ) : Out :=
  let z := judge B (x.2.getD i default).1
  if z.1 then z.2.map (fun p => (true,i,p)) else stopped

def balls (x : Batch) := ((jobs x).flatMap (ball x)).take 1
def sites (B : Machine) (x : Batch) := ((List.range x.2.length).flatMap (inspect B x)).take 1

def visit (B : Machine) (x : Batch) :=
  let z := balls x
  if z.length = 0 then sites B x else z

section Spec
variable {n m N t : ℕ} {P : Site n m} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    (A : Refined T)

def bags (P : Site n m) := List.ofFn fun i => ids (P.bag i)
def entry (M : Demand P N) (t : ℕ) := (args M t,bags P)
def batch {k : Fin A.q → ℕ} (D : ∀ i, Demand (A.site i) (k i))
    (d : Fin (n+1) → Fin (n+1) → ℚ) : Batch :=
  (List.ofFn fun i => List.ofFn (d i),List.ofFn fun i => entry (D i) t)

def job (j : A.BallJob) : Job := (j.1.val,j.2.1.val,j.2.2.1.val,j.2.2.2)

def order : Order A.BallJob :=
  (Order.fin (n+1)).prod ((Order.fin (n+1)).prod ((Order.fin A.q).prod Order.both))

def Sound (ok : Prop) (out : Out) : Prop :=
  (out = [] ∧ ok) ∨ (out = stopped ∧ ¬ (Refined.Gate t ∧ Demand.SmallLoss t)) ∨
    ∃ (i : Fin A.q), ∃ U W, out = found i.val (ids U) (ids W) ∧ (A.site i).Test t (tau t) U W

theorem every {I : Type} (l : List I) (f : I → Out) (p : I → Prop)
    (h : ∀ i, Sound A (p i) (f i)) :
    Sound A (∀ i ∈ l, p i) ((l.flatMap f).take 1) := by
  induction l with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons i l ih =>
    rcases h i with ⟨he,hi⟩|⟨he,hh⟩|⟨j,U,W,he,hh⟩
    · rw [List.flatMap_cons,he,List.nil_append]
      exact ih.imp_left (fun h => ⟨h.1,List.forall_mem_cons.mpr ⟨hi,h.2⟩⟩)
    · rw [List.flatMap_cons,he]
      exact .inr (.inl ⟨rfl,hh⟩)
    rw [List.flatMap_cons,he]
    exact .inr (.inr ⟨j,U,W,rfl,hh⟩)

theorem pure_spec (P : Site n m) (d : Fin (n+1) → ℚ) (r : ℚ) (b : Bool) :
    pure (bags P) (List.ofFn d) r b = ids (P.pureSites (fun j => decide (d j ≤ r)) b) := by
  rw [pure,bags,List.length_ofFn]
  apply ids_range
  intro i
  rw [lookup,List.all_eq_true]
  constructor
  · intro h v hv
    simpa only [lookup,decide_eq_true_eq] using h v.val ((mem_ids _ _).mpr hv)
  intro h j hj
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
  simp only [lookup,decide_eq_true_eq,h _ (Round.mem_enum.mp hv)]

variable {k : Fin A.q → ℕ} (D : ∀ i, Demand (A.site i) (k i))
  (d : Fin (n+1) → Fin (n+1) → ℚ)

theorem jobs_spec : jobs (batch A D d) = (order A).elems.map (job A) := by
  have h := Order.prod_map (Order.fin (n+1))
    ((Order.fin (n+1)).prod ((Order.fin A.q).prod Order.both))
    Fin.val (fun p => (p.1.val,p.2.1.val,p.2.2))
  have h' := Order.prod_map (Order.fin (n+1)) ((Order.fin A.q).prod Order.both)
    Fin.val (fun p => (p.1.val,p.2))
  have h'' := Order.prod_map (Order.fin A.q) Order.both Fin.val id
  simp only [List.map_id,id_eq] at h''
  rw [h',h'',Order.fin_map,Order.fin_map] at h
  simp only [jobs,batch,List.length_ofFn]
  exact h.symm

def clear (j : A.BallJob) :=
  ¬ (A.site j.2.2.1).Test t (tau t) (A.rationalShores d j).1 (A.rationalShores d j).2

theorem ball_spec (j : A.BallJob) :
    Sound A (clear A d j) (ball (batch A D d) (job A j)) := by
  simp only [ball,batch,job,lookup,entry,pure_spec,args]
  split
  · rename_i h
    exact .inr (.inr ⟨j.2.2.1,_,_,rfl,(Guard.valid_spec _ _ _ _).mp h⟩)
  rename_i h
  exact .inl ⟨rfl,fun ht => h ((Guard.valid_spec _ _ _ _).mpr ht)⟩

theorem balls_spec : Sound A (A.ballsQ d = none) (balls (batch A D d)) := by
  rw [balls,jobs_spec,List.flatMap_map]
  have h := every A (order A).elems _ _ (ball_spec A D d)
  refine h.imp_left (fun hh => ⟨hh.1,?_⟩)
  rw [Refined.ballsQ,List.find?_eq_none]
  intro j _ hj
  exact hh.2 j ((order A).all j) ((Refined.checkShores_spec _ _ _ _).mp hj)

theorem inspect_spec (B : Machine) (i : Fin A.q) :
    Sound A (0 < k i → (D i).Certificate G t) (inspect B (batch A D d) i.val) := by
  simp only [inspect,batch,lookup,entry]
  rcases judge_spec A i (D i) B with ⟨he,h⟩|⟨he,h⟩|⟨U,W,he,h⟩
  · rw [he]; exact .inr (.inl ⟨rfl,h⟩)
  · rw [he]; exact .inl ⟨rfl,h⟩
  rw [he]; exact .inr (.inr ⟨i,U,W,rfl,h⟩)

theorem sites_spec (B : Machine) :
    Sound A (∀ i, 0 < k i → (D i).Certificate G t) (sites B (batch A D d)) := by
  have h := every A (List.finRange A.q) _ _ (inspect_spec A D d B)
  have hq : (batch A D d).2.length = A.q := List.length_ofFn
  rw [sites,hq,← LeafLP.Order.fin_map,List.flatMap_map]
  exact h.imp_left (fun hh => ⟨hh.1,fun i => hh.2 i (List.mem_finRange i)⟩)

end Spec
end ThinTrees.Runtime.Deletion.Visit
