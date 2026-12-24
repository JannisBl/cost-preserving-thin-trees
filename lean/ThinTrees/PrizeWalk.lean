module

public import ThinTrees.PrizeRoutine
public import ThinTrees.RankBounds

@[expose] public section

/-! # Computing the reference order of the endpoint symbols

Insert excursions along unused tree edges, in increasing label order
among edges touching the current walk. The resulting list has length
at most 2m+1. Expand each vertex by its incident endpoint symbols and
keep the first occurrence of each symbol.
-/

namespace ThinTrees.PrizeAlgorithm
open Marginal Finset

variable {n m : ℕ}

def detour (a b : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | v :: l => if v = a then a :: b :: a :: l else v :: detour a b l

lemma detour_split {a : Fin n} (b : Fin n) {w : List (Fin n)} (ha : a ∈ w) :
    ∃ p q, w = p ++ a :: q ∧ detour a b w = p ++ a :: b :: a :: q := by
  induction w with
  | nil => simp at ha
  | cons v l ih =>
    by_cases hv : v = a
    · subst v; exact ⟨[],l,rfl,by simp [detour]⟩
    obtain ⟨p,q,hl,hd⟩ := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hv))
    exact ⟨v :: p,q,by rw [hl]; rfl,by simp [detour,hv,hd]⟩

private theorem join (s : Fin n → Bool) (p : List (Fin n)) (a : Fin n) (q : List (Fin n)) :
    changes s (p ++ a :: q) = changes s (p ++ [a]) + changes s (a :: q) := by
  induction p with
  | nil => simp [changes]
  | cons u p ih =>
    cases p with
    | nil => simp [changes]
    | cons v p =>
      simp only [List.cons_append, changes] at ih ⊢
      omega

lemma detour_spec {a : Fin n} (b : Fin n) {w : List (Fin n)} (ha : a ∈ w) :
    let l := detour a b w
    (∀ v ∈ w, v ∈ l) ∧ b ∈ l ∧ l.length = w.length + 2 ∧
    ∀ s, changes s l = changes s w + (if s a ≠ s b then 2 else 0) := by
  obtain ⟨p,q,hw,hd⟩ := detour_split b ha
  rw [hd,hw]
  refine ⟨by simp; intros; tauto,by simp,by simp; omega,fun s => ?_⟩
  rw [join s p a (b :: a :: q),join s p a q]
  by_cases h : s a ≠ s b
  · simp only [changes,ite_eq_left h,ite_eq_left (Ne.symm h)]
    omega
  · simp [changes,not_not.mp h]

variable (G : Graph n m)

def available (T : Label m) (w : List (Fin n)) :=
  T.filter fun e => G.src e ∈ w ∨ G.dst e ∈ w

def visit (e : Fin m) (w : List (Fin n)) :=
  if G.src e ∈ w then detour (G.src e) (G.dst e) w
  else detour (G.dst e) (G.src e) w

lemma visit_spec {T : Label m} {w : List (Fin n)} {e : Fin m}
    (h : e ∈ available G T w) :
    let l := visit G e w
    (∀ v ∈ w, v ∈ l) ∧ G.src e ∈ l ∧ G.dst e ∈ l ∧ l.length = w.length + 2 ∧
    ∀ s, changes s l = changes s w + (if s (G.src e) ≠ s (G.dst e) then 2 else 0) := by
  unfold visit
  split
  · rename_i hs
    obtain ⟨hsub,hd,hl,hc⟩ := detour_spec (G.dst e) hs
    exact ⟨hsub,hsub _ hs,hd,hl,hc⟩
  rename_i hs
  have hd := (mem_filter.mp h).2.resolve_left hs
  obtain ⟨hsub,hs',hl,hc⟩ := detour_spec (G.src e) hd
  exact ⟨hsub,hs',hsub _ hd,hl,fun s => by simp only [hc,ne_comm]⟩

def extend : ℕ → Label m → List (Fin n) → List (Fin n)
  | 0, _, w => w
  | k+1, T, w =>
    if h : (available G T w).Nonempty then
      let e := (available G T w).min' h
      extend k (T.erase e) (visit G e w)
    else w

lemma extend_spec (k : ℕ) (T : Label m) (w : List (Fin n)) (hk : T.card ≤ k) :
    let l := extend G k T w
    (∀ v ∈ w, v ∈ l) ∧ (∀ e ∈ T, G.src e ∈ l ↔ G.dst e ∈ l) ∧
    l.length ≤ w.length + 2*T.card ∧ ∀ s, (changes s l:ℝ) ≤
      (changes s w:ℝ) + 2 * (∑ i ∈ G.cut s, incidence T i) := by
  induction k generalizing T w with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [extend,he,incidence]
  | succ k ih =>
    rw [extend]
    split
    · rename_i h
      let e := (available G T w).min' h
      have he : e ∈ available G T w := min'_mem _ h
      have he' := (mem_filter.mp he).1
      have hc := card_erase_add_one he'
      obtain ⟨hs,h1,h2,hl,hcut⟩ := visit_spec G he
      obtain ⟨hs',hend,hl',hcut'⟩ := ih (T.erase e) (visit G e w) (by omega)
      refine ⟨fun v hv => hs' _ (hs v hv),?_,?_,fun s => (hcut' s).trans ?_⟩
      · intro f hf
        by_cases hh : f = e
        · subst f; exact iff_of_true (hs' _ h1) (hs' _ h2)
        exact hend f (mem_erase.mpr ⟨hh,hf⟩)
      · exact hl'.trans (by rw [hl]; omega)
      have hsum : (∑ i ∈ G.cut s, incidence T i) =
          (∑ i ∈ G.cut s, incidence (T.erase e) i) +
            if s (G.src e) ≠ s (G.dst e) then 1 else 0 := by
        conv_lhs => rw [← insert_erase he']
        have hsplit : incidence (insert e (T.erase e)) =
            fun i => incidence (T.erase e) i + if e = i then 1 else 0 := by
          ext i
          by_cases hi : e = i
          · subst i; simp [incidence]
          · simp [incidence,hi,Ne.symm hi]
        rw [hsplit,sum_add_distrib,sum_ite_eq]
        simp [Graph.cut]
      rw [hcut,hsum]
      split <;> push_cast <;> linarith
    rename_i h
    refine ⟨fun _ h => h,?_,by omega,fun s => ?_⟩
    · intro e he
      have hn : ¬ (G.src e ∈ w ∨ G.dst e ∈ w) :=
        fun hh => h ⟨e,mem_filter.mpr ⟨he,hh⟩⟩
      tauto
    rw [incidence_sum]
    simp

def walk (T : Label m) : List (Fin n) :=
  if h : 0 < n then extend G m T [⟨0,h⟩] else []

theorem walk_spec (hn : 0 < n) {T : Label m} (hT : G.Connects T) :
    let w := walk G T
    (∀ v, v ∈ w) ∧ w.length ≤ 2*m+1 ∧ ∀ s, (changes s w : ℝ) ≤
      2 * (∑ i ∈ G.cut s, incidence T i) := by
  have ht : T.card ≤ m := by simpa using card_le_univ T
  let a : Fin n := ⟨0,hn⟩
  obtain ⟨hs,he,hl,hc⟩ := extend_spec G m T [a] ht
  rw [walk,dite_eq_left hn]
  refine ⟨?_,hl.trans (by simp; omega),fun s => by simpa [changes] using hc s⟩
  intro v
  by_contra hv
  let r := fun t => decide (t ∈ extend G m T [a])
  have ha := hs a (by simp)
  obtain ⟨e,he',hr⟩ := hT r ⟨a,v,by simp [r,ha,hv,a]⟩
  exact hr (by simp [r,he _ he'])

def incident (O : Label m) (v : Fin n) : List (Ends m) :=
  ((List.finRange m).flatMap fun e => [(e,false),(e,true)]).filter
    (fun i => decide (i.1 ∈ O ∧ G.endpoint i = v))

lemma incident_mem {v : Fin n} {O : Label m} {i : Ends m} :
    i ∈ incident G O v ↔ i.1 ∈ O ∧ G.endpoint i = v := by
  rcases i with ⟨e,_|_⟩ <;> simp [incident]

def endpoints (w : List (Fin n)) (O : Label m) :=
  (w.flatMap (incident G O)).reverse.dedup.reverse

theorem endpoints_spec (w : List (Fin n)) (hw : ∀ v, v ∈ w) (O : Label m) :
    ListsPairs O (endpoints G w O) ∧
      ∀ s : Fin n → Bool, changes (s ∘ G.endpoint) (endpoints G w O) ≤ changes s w := by
  let f := incident G O
  let u := w.flatMap f
  have hsub : (endpoints G w O).Sublist u := by
    simpa [endpoints,f,u] using u.reverse.dedup_sublist.reverse
  refine ⟨⟨by simp [endpoints,List.nodup_dedup],?_⟩,?_⟩
  · intro i
    simp [endpoints,incident_mem,hw]
  intro s
  have hm (v : Fin n) : (f v).map G.endpoint = List.replicate (f v).length v := by
    refine List.eq_replicate_iff.mpr ⟨by simp,?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simp [f,incident_mem] at hi
    exact hi.2
  apply (changes_sublist _ hsub).trans
  rw [← changes_map,List.map_flatMap]
  simpa only [Function.comp_def,hm] using changes_repeat s (fun v => (f v).length) w

end ThinTrees.PrizeAlgorithm
