module

public import ThinTrees.OptTimeMin
public import ThinTrees.TimePoly

@[expose] public section

/-! # An integer entropy minimizer without a supplied range

Read the empty set, the full set and all singletons. Submodularity
bounds every upward increment by the corresponding singleton increment.
Applying the same upper bound to the complement gives a lower bound.
The binary length of this range selects a bounded minimizer.
-/

noncomputable section
namespace ThinTrees.EntropySFM
open MoveSearch Midpoint.Program Finset

variable {m : ℕ}

/-- Maximum absolute value among the probes. -/
def scan : List (Subsets m) → Plan (Subsets m) ℤ ℕ
  | [] => .done 0
  | X :: xs => .ask X fun a => (scan xs).bind fun t => .done (max a.natAbs t)

lemma scan_le (f : Subsets m → ℤ) (xs : List (Subsets m)) (b : ℕ)
    (hf : ∀ X, (f X).natAbs ≤ b) : (scan xs).run f ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons X xs ih =>
    simp only [scan,Plan.run,Plan.run_bind]
    exact max_le (hf X) ih

lemma le_scan (f : Subsets m → ℤ) (xs : List (Subsets m)) :
    ∀ X ∈ xs, |f X| ≤ (((scan xs).run f : ℕ):ℤ) := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    intro Y hY
    simp only [scan,Plan.run,Plan.run_bind]
    rcases List.mem_cons.mp hY with rfl|h
    · rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (le_max_left _ _)
    exact (ih Y h).trans (Int.ofNat_le.mpr (le_max_right _ _))

lemma scan_cost (f : Subsets m → ℤ) (xs : List (Subsets m)) :
    (scan xs).cost f = xs.length := by
  induction xs with
  | nil => rfl
  | cons X xs ih => simp [scan,Plan.cost,ih]

def probes (m : ℕ) : List (Subsets m) :=
  ∅ :: univ :: (List.finRange m).map fun i => {i}

lemma probes_length (m : ℕ) : (probes m).length = m+2 := by simp [probes]

def bits (m R : ℕ) := ((3+2*m)*R).size

lemma bits_le {R b : ℕ} (hr : R ≤ 2^b) : bits m R ≤ m+2+b := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have hm : 3+2*m < 2^(m+2) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := m+1)
    omega
  exact (Nat.mul_le_mul_left _ hr).trans_lt (Nat.mul_lt_mul_of_pos_right hm (by positivity))

lemma range_bound (f : Subsets m → ℤ) (hf : Submodular f) :
    let R := (scan (probes m)).run f
    ∀ X, |f X| ≤ ((2 ^ bits m R : ℕ):ℤ) := by
  intro R
  have h0 : |f ∅| ≤ (R:ℤ) := le_scan f (probes m) _ List.mem_cons_self
  have hu : |f univ| ≤ (R:ℤ) := le_scan f (probes m) _ (by simp [probes])
  have h1 (i : Fin m) : |f {i}| ≤ (R:ℤ) := le_scan f (probes m) _ (by simp [probes])
  have rise (X : Subsets m) : f X ≤ (1+2*(X.card:ℤ))*R := by
    induction X using Finset.induction_on with
    | empty => simpa using (abs_le.mp h0).2
    | @insert i X hi ih =>
      have hh := hf {i} X
      have hdis : ({i} : Subsets m) ∩ X = ∅ :=
        disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hi)
      rw [hdis,singleton_union] at hh
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith only [hh,ih,(abs_le.mp h0).1,(abs_le.mp (h1 i)).2]
  have upper (X : Subsets m) : f X ≤ (1+2*(m:ℤ))*R := by
    apply (rise X).trans
    have hc : X.card ≤ m := by simpa using card_le_univ X
    gcongr
  intro X
  have hfull := hf X Xᶜ
  rw [union_compl,inter_compl] at hfull
  apply le_trans _ (Int.ofNat_le.mpr (Nat.lt_size_self ((3+2*m)*R)).le)
  push_cast
  rw [abs_le]
  constructor
  · linarith only [hfull,(abs_le.mp h0).1,(abs_le.mp hu).1,upper Xᶜ]
  linarith only [upper X,Int.natCast_nonneg R]

def labels (E : Type) [Fintype E] : Subsets (Fintype.card E) ≃ Finset E :=
  (Fintype.equivFin E).symm.finsetCongr

def numbered (P : ∀ m, ℕ → MinPlan m) (m : ℕ) : MinPlan m :=
  (scan (probes m)).bind (fun R => P m (bits m R))

def plan (P : ∀ m, ℕ → MinPlan m) (E : Type) [Fintype E] : EntropyMin E :=
  ((numbered P (Fintype.card E)).tagQuery (labels E)).bind fun X => .done (labels E X)

def queries (p : ℕ → ℕ) (s : ℕ) := s + 2 + p (s+s+4)

theorem queries_poly {p : ℕ → ℕ} (hp : Time.Poly p) : Time.Poly (queries p) :=
  .add (.add .id (.const 2)) (hp.comp (.add (.add .id .id) (.const 4)))

variable {P : ∀ m, ℕ → MinPlan m} {p : ℕ → ℕ}
    (hP : ∀ m b, Minimizes (P m b) (p (m+b+1)) (2^b))

lemma relabel {E : Type} [Fintype E] [DecidableEq E] {f : Finset E → ℤ}
    (hf : ∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y) :
    Submodular (f ∘ labels E) := by
  intro X Y
  simpa only [Function.comp_apply,labels,Equiv.finsetCongr_apply,map_union,map_inter] using
    hf (labels E X) (labels E Y)

include hP

theorem correct (E : Type) [Fintype E] [DecidableEq E] :
    Minimizer E (plan P E).run := by
  intro f hf X
  let g := f ∘ labels E
  have hg : Submodular g := relabel hf
  obtain ⟨Y,rfl⟩ := (labels E).surjective X
  simp only [plan,Plan.run_bind,Plan.run,Plan.run_tagQuery,numbered]
  exact (hP _ _).correct g hg (range_bound g hg) Y

theorem cost (hp : Time.Poly p) (E : Type) [Fintype E] [DecidableEq E] :
    SFMQueries (plan P E).logQueries (queries p) := by
  intro f b hf hb
  let g := f ∘ labels E
  have hg : Submodular g := relabel hf
  let m := Fintype.card E
  let R := (scan (probes m)).run g
  have hR : R ≤ 2^b := scan_le g _ _ fun X => hb _
  have hw : bits m R ≤ m+2+b := bits_le hR
  simp only [plan,Plan.log_length,Plan.cost_bind,Plan.cost,add_zero,Plan.cost_tagQuery,
    numbered,scan_cost,probes_length]
  refine Nat.add_le_add (by omega) (((hP m (bits m R)).calls g hg
    (range_bound g hg)).trans (hp.mono ?_))
  omega

end ThinTrees.EntropySFM
