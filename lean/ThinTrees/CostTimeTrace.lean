module

public import ThinTrees.CostTime

@[expose] public section

/-! # Deterministic trace of the product construction

Enumerate ordered triples once in lexicographic order and retain the two
parts of every returned minimum cut. Scan these answers for a tight
proper nonsingleton, choosing the least in colexicographic order. This
has the same result as the finite-set definition, including ties, without
deduplicating the candidates or repeating any call to the solver.
-/

namespace ThinTrees.CostLP
open Finset Marginal Decomposition Closure

variable {n m N b : ℕ} {G : Graph n m} {x : QVector m}

structure Page (m : ℕ) where
  n : ℕ
  G : Graph n m
  x : QVector m
  answers : List (Closure.Triple n × Cut n m)

namespace Page

def triplesList (n : ℕ) : List (Closure.Triple n) :=
  List.finRange n ×ˢ (List.finRange n ×ˢ List.finRange n)

theorem triples_length (n : ℕ) : (triplesList n).length = n^3 := by
  simp only [triplesList,List.length_product,List.length_finRange]
  ring

theorem triples_mem (u : Closure.Triple n) : u ∈ triplesList n := by
  rcases u with ⟨a,b,c⟩
  simp [triplesList,List.mem_product,List.mem_finRange]

variable (P : Page m)

def eligible (W : Finset (Fin P.n)) :=
  decide (2 ≤ W.card ∧ W.card < P.n ∧ ∑ e ∈ P.G.inside W, P.x e = (W.card:ℚ)-1)

def candidates : List (Colex (Finset (Fin P.n))) :=
  ((P.answers.map fun r => r.2.1).filter P.eligible).map toColex

def choose : Option {W : Finset (Fin P.n) // W.Nonempty} :=
  match P.candidates.min? with
  | none => none
  | some w => if h : (ofColex w).Nonempty then some ⟨ofColex w,h⟩ else none

theorem candidates_bound : P.candidates.length ≤ P.answers.length := by
  rw [candidates,List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_map _).le

/-- For each triple charge all vertex and edge labels of the network,
all its arcs, one scan of the labels to test the returned shore, the
number of summands and a full comparison of the colex masks. -/
def visits (r : Closure.Triple P.n × Cut P.n m) :=
  (P.n+m+2) + (3*P.n+3*m) + (P.n+m) + (P.G.inside r.2.1).card + P.n

/-- Rank computations for renumbering can use one vertex scan per
vertex. Charge both masks and the two endpoint maps for both children. -/
def work := (P.answers.map P.visits).sum + P.n*P.n + 6*m + 1

def Good (L : CutRoutine m) (N b : ℕ) : Prop :=
  CutSize N b P.G P.x ∧ P.answers = (triplesList P.n).map (fun t => (t,L.solve P.G P.x t)) ∧
    P.answers.length = P.n^3 ∧
    (∀ t C, (t,C) ∈ P.answers →
      (triple P.G (real P.x) t.1 t.2.1 t.2.2).Minimum C ∧
      ∀ E ⊆ P.G.inside C.1, width (∑ i ∈ E, P.x i) ≤ m*(b+1)+1)

def pageBound (N m : ℕ) :=
  N^3 * ((N+m+2) + (3*N+3*m) + (N+m) + m + N) + N*N + 6*m + 1

theorem work_le {L : CutRoutine m} (h : P.Good L N b) : P.work ≤ pageBound N m := by
  have hn := h.1.1
  have he := h.2.2.1
  have hs : (P.answers.map P.visits).sum ≤
      (P.answers.map P.visits).length • ((N+m+2) + (3*N+3*m) + (N+m) + m + N) := by
    apply List.sum_le_length_nsmul
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have hh : (P.G.inside r.2.1).card ≤ m := by simpa using card_le_univ (P.G.inside r.2.1)
    unfold visits
    omega
  rw [List.length_map,he,smul_eq_mul] at hs
  unfold work pageBound
  gcongr
  exact hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _))

end Page

namespace CutRoutine
variable (L : CutRoutine m)

abbrev page (G : Graph n m) (x : QVector m) : Page m :=
  ⟨n,G,x,(Page.triplesList n).map (fun t => (t,L.solve G x t))⟩

theorem page_good (h : CutSize N b G x) : (L.page G x).Good L N b := by
  refine ⟨h,rfl,by simp [page,Page.triples_length],?_⟩
  intro t C ht
  obtain ⟨u,_,he⟩ := List.mem_map.mp ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  refine ⟨L.minimum G x h.2.2.1 _ _ _,fun E _ => (subset_sum_bits x E).trans ?_⟩
  have := h.2.1
  gcongr

theorem page_candidates (G : Graph n m) (x : QVector m) :
    (L.page G x).candidates.toFinset = L.candidates G x := by
  have hu : (Page.triplesList n).toFinset = univ :=
    eq_univ_of_forall (fun t => List.mem_toFinset.mpr (Page.triples_mem t))
  simp only [Page.candidates,Page.eligible,page,List.map_map,Function.comp_def,List.toFinset_map,
    List.toFinset_filter,decide_eq_true_eq,candidates,hu]

theorem page_choice (G : Graph n m) (x : QVector m) :
    (L.page G x).choose =
      if h : (L.candidates G x).Nonempty then some (L.pick G x h) else none := by
  let P := L.page G x
  have he (w) : w ∈ P.candidates ↔ w ∈ L.candidates G x := by
    exact (List.mem_toFinset (a := w) (l := P.candidates)).symm.trans (by rw [L.page_candidates])
  rw [Page.choose]
  split_ifs with h
  · let w := (L.candidates G x).min' h
    have hmin : P.candidates.min? = some w := List.min?_eq_some_iff.mpr
      ⟨(he w).mpr (min'_mem _ h),fun u hu => min'_le _ _ ((he u).mp hu)⟩
    have hn : (ofColex w).Nonempty := (L.pick G x h).2
    rw [hmin]
    simp only [hn,dite_true]
    rfl
  have hnil : P.candidates = [] := by
    by_contra hn
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ hn
    exact h ⟨w,(he w).mp hw⟩
  rw [List.min?_eq_none_iff.mpr hnil]

/-- The current page is evaluated once and then used in both the return
trace and the decision that selects the next two subproblems. -/
def trace : ℕ → {n : ℕ} → Graph n m → QVector m → Formulation m × List (Page m)
  | 0, _, G, x => (terminal G x,[])
  | k+1, _, G, x =>
    let B := page L G x
    match B.choose with
    | none => (terminal G x,[B])
    | some U =>
      let p := numbering U.1 U.2
      let D := G.inside U.1
      let l := trace k (quotient G p.left) (restrict D x)
      let r := trace k (quotient G p.right) (restrict Dᶜ x)
      (.split D l.1 r.1, B :: (l.2 ++ r.2))

/-- Both the returned product and the exact number of solver calls are
unchanged. Every page contains the actual minimizers for its own input. -/
theorem trace_spec {k : ℕ} (h : L.Sized N b k G x) :
    let B := L.trace k G x
    B.1 = (L.build k G x).1 ∧
      B.2.length ≤ B.1.nodes ∧
      (B.2.map fun P => P.answers.length).sum = (L.build k G x).2 ∧
      ∀ P ∈ B.2, P.Good L N b := by
  induction k generalizing n x with
  | zero => simp [trace,build]
  | succ k ih =>
    rw [Sized] at h
    have good := L.page_good h.1
    have hlen := good.2.2.1
    change (L.page G x).answers.length = n^3 at hlen
    rw [trace,build]
    simp only [page_choice]
    by_cases hsome : (L.candidates G x).Nonempty
    · simp only [hsome,dite_true]
      obtain ⟨hl,hr⟩ := h.2 hsome
      obtain ⟨leq,llen,lcount,lgood⟩ := ih hl
      obtain ⟨req,rlen,rcount,rgood⟩ := ih hr
      simp only [Formulation.nodes,List.length_cons,List.length_append,List.map_cons,
        List.sum_cons,List.map_append,List.sum_append,lcount,rcount,hlen,Closure.triples]
      refine ⟨by rw [leq,req],Nat.add_le_add_right (Nat.add_le_add llen rlen) _,?_,?_⟩
      · omega
      intro P hp
      rcases List.mem_cons.mp hp with rfl|hmem
      · exact good
      exact (List.mem_append.mp hmem).elim (lgood P) (rgood P)
    · simp only [hsome,dite_false,terminal,Formulation.nodes,List.length_cons,List.length_nil,List.map_cons,
        List.sum_cons,List.map_nil,List.sum_nil,add_zero,hlen,Closure.triples]
      exact ⟨trivial,le_rfl,trivial,by simpa using good⟩

def workBound (n m : ℕ) := 2*(n+1)*Page.pageBound n m

structure Traced (G : Graph n m) (x : QVector m) (b : ℕ) : Prop where
  product : (L.trace n G x).1 = (L.build n G x).1
  pages : (L.trace n G x).2.length ≤ 2*(n+1)
  solves : ((L.trace n G x).2.map fun P => P.answers.length).sum = (L.build n G x).2
  good : ∀ P ∈ (L.trace n G x).2, P.Good L n b
  work : ((L.trace n G x).2.map Page.work).sum ≤ workBound n m

theorem traced (h : Built L G x b) : L.Traced G x b := by
  obtain ⟨he,hlen,hc,hg⟩ := L.trace_spec h.inputs
  rw [he] at hlen
  have hp := hlen.trans h.nodes
  refine ⟨he,hp,hc,hg,?_⟩
  refine le_trans (List.sum_le_length_nsmul _ (Page.pageBound n m) ?_) ?_
  · intro y hy
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hy
    exact P.work_le (hg P hP)
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hp

end CutRoutine
end ThinTrees.CostLP
