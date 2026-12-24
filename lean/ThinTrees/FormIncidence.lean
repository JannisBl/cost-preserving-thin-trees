module

public import ThinTrees.FormDyadic

@[expose] public section

/-! # Orienting the records at their selected centers -/

noncomputable section
namespace ThinTrees.Form.Prices
open Finset Tour
open scoped Classical
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P} {k : P.Edge → ℤ}

abbrev Label (n : ℕ) := Σ _j : ℤ, Vertex n

/-- A mark uses the center as its first endpoint and keeps the edge label
in the current quotient as its color source. -/
def Incident (Q : Blocks P) (k : P.Edge → ℤ) (l : Label n) (e : P.Edge) (y : Vertex n) :=
  e ∈ bucket Q k l.1 ∧
    ((l.2 = src P e ∧ y = dst P e) ∨ (y = src P e ∧ l.2 = dst P e))

theorem incident {l : Label n} (hl : l.2 ∈ endpoint Q k l.1) :
    ∃ e y, Incident Q k l e y := by
  obtain ⟨e,he,hs⟩ := (mem_filter.mp hl).2
  rcases hs with hs|hs
  · exact ⟨e,_,he,Or.inl ⟨hs,rfl⟩⟩
  · exact ⟨e,_,he,Or.inr ⟨rfl,hs⟩⟩

variable {L : Finset (Label n)} {r : L → P.Edge} {y : L → Vertex n}

theorem twice (hr : ∀ i : L, Incident Q k i (r i) (y i)) (e : P.Edge) :
    (univ.filter (fun i : L => r i = e)).card ≤ 2 := by
  let S := univ.filter (fun i : L => r i = e)
  have hs (i : L) (hi : i ∈ S) : Incident Q k i e (y i) :=
    (mem_filter.mp hi).2 ▸ hr i
  have he (i : L) (hi : i ∈ S) : i.val.1 = k e := (mem_filter.mp (hs i hi).1).2.symm
  have hcard : ({src P e,dst P e} : Finset (Vertex n)).card ≤ 2 := by
    by_cases h : src P e = dst P e <;> simp [h]
  refine le_trans (card_le_card_of_injOn (fun i : L => i.val.2) ?_ ?_) hcard
  · intro i hi
    rcases (hs i hi).2 with hh|hh
    · exact mem_insert.mpr (Or.inl hh.1)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hh.2))
  · intro i hi j hj hij
    exact Subtype.ext (Sigma.ext ((he i hi).trans (he j hj).symm) (heq_of_eq hij))

theorem marker_length (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hk : Bins Q k)
    {l : Label n} {e : P.Edge} {v : Vertex n} (h : Incident Q k l e v) :
    l.2 ≠ v ∧ d Q l.2 v ≤ 4 * rad l.1 := by
  have he : d Q l.2 v = d Q (src P e) (dst P e) := by
    rcases h.2 with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,hd.symm]
  refine ⟨fun heq => ?_,he.trans_le (short hk h.1)⟩
  have hh := long ht hn hQ hk h.1
  rw [← he,heq,hd.diag] at hh
  exact (not_lt.mpr (div_nonneg
    (mul_nonneg (sep_pos (gamma_ge ht)).le (rad_pos l.1).le) (by norm_num))) hh

theorem realize (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q)) (hQ : Test Q) (hk : Bins Q k)
    (hin : ∀ l ∈ L, l.2 ∈ endpoint Q k l.1)
    (hsep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → i.1 = j.1 → 900 * rad i.1 < d Q i.2 j.2) :
    ∃ F : Class P (totalTest Q) (eps T) (w Q), F.cost = ∑ l ∈ L, rad l.1 := by
  choose r y h using fun i : L => incident (l := i.val) (hin _ i.property)
  let M : Marks P L := {
    x := fun i => i.val.2
    y := y
    color := fun i => (r i).1
    r := fun i => rad i.val.1
    d := d Q
    A := T.load
    D := length T (d Q)
    κ := kappa t }
  have hlen (i : L) := marker_length ht hn hd hQ hk (h i)
  have hκ : 0 < (kappa t : ℝ) := lt_of_lt_of_le
    (show 0 < (t:ℝ)^(1/3:ℝ) by positivity) (Nat.le_ceil _)
  have hg : M.Geometry := by
    refine ⟨hκ,hd.nn,hd.diag,hd.symm,hd.tri,fun i => ⟨i.val.1,rfl⟩,fun i => (hlen i).2,
      fun i j hne he => ?_,length_nn T hd.nn⟩
    exact hsep _ i.property _ j.property (fun hij => hne (Subtype.ext hij)) (rad_inj he)
  have hm : P.Marks M := ⟨r,fun _ => rfl,twice h,fun i => (h i).2⟩
  refine ⟨⟨L,M,hg,hm,rfl,rfl,rfl,rfl,fun i => (hlen i).1,
    fun i => (bin_price hk (h i).1).1.trans (le_highest P _ _)⟩,?_⟩
  exact sum_coe_sort L (fun l => rad l.1)

end ThinTrees.Form.Prices
