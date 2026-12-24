module

public import ThinTrees.ExecSitesExtract
public import ThinTrees.ExecSitesUnions
public import ThinTrees.RuntimeEntropyBisect

@[expose] public section

/-! # The sparse quotient selection used on both sides of a split -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Site.DenseSearch PackingAlgorithm
open Deletion (encIds)
open Deletion.Orient (Quotient encQuotient)
open Deletion.Visit (Bags encBags)

def rateCeil (t : ℕ) (r : Rate) := min t ⌈(r.1:ℚ)/r.2⌉₊

def sparse (t : ℕ) (r : Rate) (g : Quotient) (l : List ℕ) (a : Bags) (s : List Bool) : Cell :=
  let u := maximum g (rateCeil t r) s
  let e := extract g l u
  ((e.1,a),e.2,r)

section Time
variable {X : Type} {enc : X ↪ List Bool} {t : X → ℕ} {r : X → Rate}
  {g : X → Quotient} {l : X → List ℕ} {a : X → Bags} {s : X → List Bool}

theorem rateCeil_time (ht : ComputableInPolyTime t enc encUnary)
    (hr : ComputableInPolyTime r enc encRate) :
    ComputableInPolyTime (fun x => rateCeil (t x) (r x)) enc encUnary :=
  binary_min_unary' ht (RuntimeThreshold.ceil_time.comp
    (rat_div' (rat_natCast.comp hr.fst') (rat_natCast.comp hr.snd')))

theorem sparse_time (ht : ComputableInPolyTime t enc encUnary)
    (hr : ComputableInPolyTime r enc encRate)
    (hg : ComputableInPolyTime g enc encQuotient) (hl : ComputableInPolyTime l enc encIds)
    (ha : ComputableInPolyTime a enc encBags) (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => sparse (t x) (r x) (g x) (l x) (a x) (s x)) enc encCell := by
  have hm := maximum_time (Deletion.Orient.binary_time.comp hg) (rateCeil_time ht hr) hs
  have he := extract_time hg hl hm
  exact (he.fst'.prod ha).prod (he.snd'.prod hr)

end Time

variable {n m d t a K : ℕ} {G : Graph (n+1) m}

theorem sparse_eq (o : Optimizer a t 1 K) (ho : o.partition = none)
    (p : Price) (B : Site.Bags n d) (H : Graph d a) (tag : Fin a → Fin m) (S : Finset (Fin a))
    (hd : 2 ≤ d)
    (hc : ∀ e ∈ S, G.src (tag e) ∈ B.bag (H.src e) ∧ G.dst (tag e) ∈ B.bag (H.dst e))
    (hp : ∀ e ∈ S, H.src e ≠ H.dst e)
    (hs : H.StrongOn S p.level) (hr : Tracks p n t (d-1) p.level) (hq : 0 < p.level) :
    sparse t (rate p) (graph H) (List.ofFn (fun e => (tag e).val)) (bags B) (maskOf S) =
      cell (Site.DenseSearch.select o p B H tag S hd hc hp hs hr hq).site p := by
  cases d with
  | zero => omega
  | succ d =>
    have hb : p.ceil ≤ t := hr.ceil.le.trans (Nat.ceil_le.mpr hr.rate.upper)
    have hb' : 0 < p.ceil := hr.ceil.symm ▸ (Nat.ceil_pos.mpr hq)
    have he : rateCeil t (rate p) = p.ceil := min_eq_right hb
    simp only [sparse,he,maximum_eq o ho (hs.trees_nonempty hq) hb hb',extract_eq]
    rfl

end ThinTrees.Runtime.ExecSites
