module

public import ThinTrees.ResponseTimeEntries

@[expose] public section

/-! # Rational traces of both maximum searches

Record the signed difference tested at each list position, including
the initial zero candidate and the seed of each nonempty quotient.
The same comparison rule handles ties in both searches.
-/

noncomputable section
namespace ThinTrees.Refined.Response
open Form Finset Optimization
variable {n m t b a : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Panel P} {I : ℚ → Prop}

def compareCost (a : ℕ) := a+a+1

def search {α : Type*} (w : α → ℚ) (seed : α) : List α → α × List ℚ
  | [] => (seed,[])
  | x :: xs =>
    let y := search w seed xs
    let d := w x - w y.1
    (if d < 0 then y.1 else x, d :: y.2)

theorem search_spec {α : Type*} {w : α → ℚ} {seed : α} {xs : List α}
    (hs : Work I a (w seed)) (h : ∀ x ∈ xs, Work I a (w x)) :
    let y := search w seed xs
    y.1 = greatest w seed xs ∧ y.2.length = xs.length ∧
      (∀ d ∈ y.2, Work I (compareCost a) d) ∧ Work I a (w y.1) := by
  induction xs with
  | nil => simp [search,greatest,hs]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨he,hl,hd,hy⟩ := ih ht
    simp only [search,greatest,List.length_cons,hl,List.forall_mem_cons]
    refine ⟨by simp [he,sub_neg],trivial,⟨hx.sub hy,hd⟩,?_⟩
    split <;> assumption

theorem candidate {F : Menu R} {X : QMat n} (hx : X = 0 ∨ X ∈ choices F) (i j : Fin n) :
    Work I (chosen n t) (X i j) := by
  rcases hx with rfl|hx
  · exact zero.mono (by unfold chosen matrix; omega)
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact chosen_work _ _ _

def classRun (F : Menu R) := search (gainQ R) 0 (choices F)

theorem winner_spec (h : PanelBits R b) (F : Menu R) :
    (classRun F).1 = winner F ∧ (classRun F).2.length = F.count ∧
    (∀ d ∈ (classRun F).2, Work (Panel.input R) (compareCost (gain n t b)) d) ∧
    Work (Panel.input R) (gain n t b) (gainQ R (winner F)) := by
  have he := search_spec (w := gainQ R) (seed := 0) (xs := choices F)
    (gain_work h (candidate (F := F) (.inl rfl)))
    (fun _ hx => gain_work h (candidate (F := F) (.inr hx)))
  exact ⟨he.1,he.2.1.trans (by simp [choices]),he.2.2.1,
    by rw [winner,← he.1]; exact he.2.2.2⟩

theorem winner_work (F : Menu R) (i j : Fin n) : Work I (chosen n t) (winner F i j) :=
  candidate (F := F) (greatest_spec _ _ _).1 _ _

theorem metric_work (F : Menu R) (i j : Fin n) : Work I (metric n t) (metricQ F i j) :=
  (lap_work T i j).add (winner_work F i j)

def siteRun (R : Panel P) (f : Fin P.q) : Option P.Edge × List ℚ :=
  if h : 0 < P.ne f then
    let v := search (fun i => ticket R ⟨f,i⟩) ⟨0,h⟩ (List.finRange _)
    (some ⟨f,v.1⟩,v.2)
  else (none,[])

theorem champion_spec (h : PanelBits R b) (f : Fin P.q) :
    (siteRun R f).1 = champion R f ∧ (siteRun R f).2.length = P.ne f ∧
    ∀ d ∈ (siteRun R f).2, Work (Panel.input R) (compareCost (Prices.priceCost n t b)) d := by
  simp only [siteRun,champion]
  split
  · rename_i hf
    have he := search_spec (w := fun i => ticket R ⟨f,i⟩) (seed := ⟨0,hf⟩) (xs := List.finRange _)
      (h.represents.price_work _) (fun _ _ => h.represents.price_work _)
    exact ⟨by rw [he.1],he.2.1.trans (by simp),he.2.2.1⟩
  rename_i hf
  simp [Nat.eq_zero_of_not_pos hf]

theorem champions (h : PanelBits R b) :
    ∑ f, (siteRun R f).2.length = Fintype.card P.Edge := by
  have he (f : Fin P.q) := (champion_spec h f).2.1
  simp [he,Pool.Edge,Fintype.card_sigma]

theorem prize_work (R : Panel P) (e : P.Edge) : Work I (t+1) (prizes R e) := by
  rw [prizes]
  split
  · exact (Work.nat _).mono (Nat.add_le_add_right (power_limit (by decide) (by decide) _).1 1)
  exact zero.mono (by omega)

theorem choices_bound (F : Menu R) : F.count ≤ 640000000*t := by
  have hf : F.count ≤ 640000000*gamma t := by exact_mod_cast F.few
  refine hf.trans (Nat.mul_le_mul_left _ ?_)
  rw [← (power_parameters t).1]
  exact (power_limit (by decide) (by decide) _).1

end ThinTrees.Refined.Response
