module

public import ThinTrees.PrizeHalving

@[expose] public section

/-! # Maximum-prize independent set when the doubling trials fail -/

noncomputable section
namespace ThinTrees.Greedy
open Finset
open scoped Classical

variable {m : ℕ} (B : Set (Finset (Fin m))) (p : EdgeVec m)

def first (S : Finset (Fin m)) (h : S.Nonempty) : Fin m :=
  (S.filter (fun e => p e = S.sup' h p)).min' (by
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' h p
    exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩)

theorem first_spec (S : Finset (Fin m)) (h : S.Nonempty) :
    first p S h ∈ S ∧ ∀ i ∈ S, p i ≤ p (first p S h) := by
  have hc : first p S h ∈ S.filter (fun e => p e = S.sup' h p) := min'_mem _ _
  obtain ⟨he,hp⟩ := mem_filter.mp hc
  exact ⟨he, fun i hi => hp.symm ▸ le_sup' p hi⟩

def pick (I : Finset (Fin m)) (e : Fin m) :=
  if insert e I ∈ independentSets B then insert e I else I

/-- One independence test per symbol. The label breaks equal-prize ties. -/
def run : ℕ → Finset (Fin m) → Finset (Fin m) → Finset (Fin m)
  | 0, _, I => I
  | k+1, S, I =>
    if h : S.Nonempty then
      let e := first p S h
      run k (S.erase e) (pick B I e)
    else I

theorem extend (hex : HasExchange B) {S I T : Finset (Fin m)}
    (ht : T ∈ B) (hi : I ⊆ T) (hu : T ⊆ I ∪ S) (h : S.Nonempty) :
    let e := first p S h
    ∃ V ∈ B, pick B I e ⊆ V ∧ V ⊆ pick B I e ∪ S.erase e ∧
      cost p (incidence T) ≤ cost p (incidence V) := by
  intro e
  have sub : I ⊆ pick B I e := by unfold pick; split <;> simp
  have rem (a) (ha : a ∈ T) (hne : a ≠ e) : a ∈ pick B I e ∪ S.erase e := by
    rcases mem_union.mp (hu ha) with ha|ha
    · exact mem_union_left _ (sub ha)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne,ha⟩)
  by_cases he : e ∈ T
  · have he' : insert e I ∈ independentSets B := ⟨T,ht,insert_subset he hi⟩
    have hp : pick B I e = insert e I := ite_eq_left he'
    refine ⟨T,ht,hp.symm ▸ insert_subset he hi,?_,le_rfl⟩
    intro a ha
    by_cases h' : a = e
    · exact mem_union_left _ (by simp [hp,h'])
    exact rem a ha h'
  by_cases he' : insert e I ∈ independentSets B
  · have hp : pick B I e = insert e I := ite_eq_left he'
    obtain ⟨A,hA,hs⟩ := he'
    obtain ⟨f,hf,hfa,_,hv⟩ := symmetric_exchange B hex A T hA ht e
      (hs (mem_insert_self e I)) he
    have hfI : f ∉ I := fun hh => hfa (hs (mem_insert_of_mem hh))
    have hle := (first_spec p S h).2 f ((mem_union.mp (hu hf)).resolve_left hfI)
    refine ⟨_,hv,?_,?_,?_⟩
    · rw [hp]
      have sube : I ⊆ T.erase f := fun a ha => mem_erase.mpr
        ⟨fun h => hfI (h ▸ ha),hi ha⟩
      exact insert_subset_insert e sube
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_union_left _ (by simp [hp])
      have hh := (mem_erase.mp ha).2
      exact rem _ hh (fun h => he (h ▸ hh))
    · rw [cost_incidence,cost_incidence,sum_insert (fun h => he (mem_of_mem_erase h)),
        ← add_sum_erase T p hf]
      exact add_le_add_left hle _
  · refine ⟨T,ht,?_,fun a ha => rem _ ha (fun h => he (h ▸ ha)),le_rfl⟩
    simpa [pick,he'] using hi

theorem run_correct (hex : HasExchange B) (k : ℕ) (S I T : Finset (Fin m))
    (ht : T ∈ B) (hi : I ⊆ T) (hu : T ⊆ I ∪ S) (hk : S.card ≤ k) :
    run B p k S I ∈ B ∧ cost p (incidence T) ≤ cost p (incidence (run B p k S I)) := by
  induction k generalizing S I T with
  | zero =>
    have hs := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hh : T = I := Subset.antisymm (by simpa [hs] using hu) hi
    simp [run,←hh,ht]
  | succ k ih =>
    rw [run]
    split
    · rename_i h
      obtain ⟨V,hv,hsub,hu',hc⟩ := extend B p hex ht hi hu h
      have hl := card_erase_lt_of_mem (first_spec p S h).1
      obtain ⟨h₁,h₂⟩ := ih _ _ V hv hsub hu' (by omega)
      exact ⟨h₁,hc.trans h₂⟩
    · rename_i h
      have hs := not_nonempty_iff_eq_empty.mp h
      have hh : T = I := Subset.antisymm (by simpa [hs] using hu) hi
      simp [←hh,ht]

def best := run B p m univ ∅

theorem fallback (hb : B.Nonempty) (hex : HasExchange B) (hp : ∀ i, 0 ≤ p i)
    {d : EdgeVec m} (hd : d ∈ independencePoly B) :
    best B p ∈ independentSets B ∧ cost p d ≤ cost p (incidence (best B p)) := by
  have h (T) (ht : T ∈ B) := run_correct B p hex m univ ∅ T ht
    (empty_subset _) (by simp) (by simp)
  obtain ⟨T,ht⟩ := hb
  refine ⟨⟨_,(h T ht).1,Subset.refl _⟩,?_⟩
  have hsub : incidence '' independentSets B ⊆
      (costMap p) ⁻¹' Set.Iic (cost p (incidence (best B p))) := by
    rintro _ ⟨I,⟨V,hv,hI⟩,rfl⟩
    refine le_trans ?_ (h V hv).2
    change cost p (incidence I) ≤ cost p (incidence V)
    rw [cost_incidence,cost_incidence]
    exact sum_le_sum_of_subset_of_nonneg hI (fun i _ _ => hp i)
  exact convexHull_min hsub ((convex_Iic (𝕜 := ℝ) _).linear_preimage _) hd

end ThinTrees.Greedy
