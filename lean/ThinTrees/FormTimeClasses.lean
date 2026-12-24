module

public import ThinTrees.FormTimeScale

@[expose] public section

/-! # From the computed centers to the actual marked classes

Each kept endpoint scans the supplied enumeration of the records for
the first incident record in its own bin. Its other endpoint is read
from the original graph. All comparisons take place over the rationals
or on finite labels.
-/

namespace ThinTrees.Form.Prices.Center
open Tour Finset BinScan
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {R : Data P} {L : List P.Edge}

def matchesQ (R : Data P) (b : ℕ) (l : Label n) (e : P.Edge) :=
  decide (e ∈ highQ R ∧ binsQ R b e = l.1 ∧ (l.2 = src P e ∨ l.2 = dst P e))

def orient (P : Pool T) (l : Label n) (e : P.Edge) :=
  if l.2 = src P e then dst P e else src P e

def first (R : Data P) (b : ℕ) (L : List P.Edge) (l : Label n) :=
  (L.find? (matchesQ R b l)).map fun e => (e,orient P l e)

theorem first_spec (h : Represents R Q b) (hl : ∀ e, e ∈ L)
    {l : Label n} (hv : l.2 ∈ endpoint Q (binsQ R b) l.1) :
    ∃ e y, first R b L l = some (e,y) ∧ Incident Q (binsQ R b) l e y := by
  rw [first]
  cases he : L.find? (matchesQ R b l) with
  | none =>
    obtain ⟨e,he',hx⟩ := (mem_filter.mp hv).2
    obtain ⟨hi,hj⟩ := mem_filter.mp he'
    have hnot := List.find?_eq_none.mp he e (hl e)
    rw [matchesQ,decide_eq_true_eq,h.high] at hnot
    exact (hnot ⟨hi,hj,hx⟩).elim
  | some e =>
    have hs := List.find?_some he
    rw [matchesQ,decide_eq_true_eq,h.high] at hs
    refine ⟨e,orient P l e,rfl,mem_filter.mpr ⟨hs.1,hs.2.1⟩,?_⟩
    by_cases hx : l.2 = src P e
    · exact .inl ⟨hx,by simp [orient,hx]⟩
    exact .inr ⟨by simp [orient,hx],hs.2.2.resolve_left hx⟩

def active (R : Data P) (b : ℕ) := (highQ R).image (binsQ R b)

def kept (R : Data P) (b : ℕ) (ht : 0 < t) (c : Fin (quotaQ t)) : Finset (Label n) :=
  (active R b).sigma fun j => (compute R b j).2.filter fun v => colors R b ht j v = c

theorem kept_endpoint (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (c : Fin (quotaQ t)) (i : ↥(kept R b ht c)) :
    i.val.2 ∈ endpoint Q (binsQ R b) i.val.1 :=
  (slice h ht hn hd hQ i.val.1).sub (mem_filter.mp (mem_sigma.mp i.property).2).1

def recordAt (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) (c : Fin (quotaQ t)) (i : ↥(kept R b ht c)) :=
  (first R b L i.val).get (by
    obtain ⟨_,_,he,_⟩ := first_spec h hl (kept_endpoint h ht hn hd hQ c i)
    rw [he]; rfl)

theorem incidentAt (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) (c : Fin (quotaQ t)) (i : ↥(kept R b ht c)) :
    let p := recordAt h ht hn hd hQ hl c i
    Incident Q (binsQ R b) i.val p.1 p.2 := by
  obtain ⟨e,y,he,hi⟩ := first_spec h hl (kept_endpoint h ht hn hd hQ c i)
  have he' : recordAt h ht hn hd hQ hl c i = (e,y) := by
    apply Option.some.inj
    rw [recordAt,Option.some_get,he]
  simp only [he']
  exact hi

noncomputable def makeClass (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) (c : Fin (quotaQ t)) :
    Class P (totalTest Q) (eps T) (w Q) := by
  let U := kept R b ht c
  let z := recordAt h ht hn hd hQ hl c
  let M : Marks P U := {
    x := fun i => i.val.2
    y := fun i => (z i).2
    color := fun i => (z i).1.1
    r := fun i => rad i.val.1
    d := d Q
    A := T.load
    D := length T (d Q)
    κ := kappa t }
  have hi (i : U) : Incident Q (binsQ R b) i.val (z i).1 (z i).2 := incidentAt h ht hn hd hQ hl c i
  have hlen (i : U) := marker_length ht hn hd hQ (h.bins hd) (hi i)
  have hκ : 0 < (kappa t : ℝ) := lt_of_lt_of_le
    (show 0 < (t:ℝ)^(1/3:ℝ) by positivity) (Nat.le_ceil _)
  have hg : M.Geometry := by
    refine ⟨hκ,hd.nn,hd.diag,hd.symm,hd.tri,fun i => ⟨i.val.1,rfl⟩,fun i => (hlen i).2,
      fun i j hne he => ?_,length_nn T hd.nn⟩
    have hx : i.val.1 = j.val.1 := rad_inj he
    have hj := (mem_sigma.mp j.property).2
    rw [← hx] at hj
    exact coloring h ht hn hd hQ _ c _ (mem_sigma.mp i.property).2 _ hj
      (fun hh => hne (Subtype.ext (Sigma.ext hx (heq_of_eq hh))))
  have hm : P.Marks M := ⟨fun i => (z i).1,fun _ => rfl,twice hi,fun i => (hi i).2⟩
  exact ⟨U,M,hg,hm,rfl,rfl,rfl,rfl,fun i => (hlen i).1,
    fun i => (bin_price (h.bins hd) (hi i).1).1.trans (le_highest P _ _)⟩

theorem total (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) :
    ∑ c, (makeClass h ht hn hd hQ hl c).cost =
      ∑ j ∈ active R b, ((compute R b j).2.card : ℝ) * rad j := by
  have he (c : Fin (quotaQ t)) : (makeClass h ht hn hd hQ hl c).cost =
      ∑ i ∈ kept R b ht c, rad i.1 := sum_coe_sort (kept R b ht c) (fun l => rad l.1)
  simp only [he,kept,sum_sigma]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_fiberwise (compute R b j).2 (colors R b ht j) (fun _ => rad j),sum_const,nsmul_eq_mul]

noncomputable def classes (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) : Classes P (totalTest Q) (eps T) (w Q) 640000000 := by
  let S := slice h ht hn hd hQ
  let J := active R b
  refine ⟨quotaQ t,by rw [quotaQ_eq]; exact (quota_eq t).le,makeClass h ht hn hd hQ hl,?_⟩
  have hs := sum_le_sum (s := J) fun j _ => (S j).bound
  have hmap : ∀ e ∈ high Q, binsQ R b e ∈ J := fun e he =>
    mem_image_of_mem _ (show e ∈ highQ R by rw [h.high]; exact he)
  unfold bucket at hs
  rw [sum_fiberwise_of_maps_to hmap,← Finset.mul_sum,sum_add_distrib] at hs
  rw [total]
  refine (low_cost hd).trans (add_le_add le_rfl (hs.trans ?_))
  exact mul_le_mul_of_nonneg_left (add_le_add (removed J S ht hd) le_rfl) (by positivity)

end ThinTrees.Form.Prices.Center
