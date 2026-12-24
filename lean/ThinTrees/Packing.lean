module

public import ThinTrees.FrameTree
public import ThinTrees.Bounds

@[expose] public section
/-! # The initial packing in Section 2.1

Edges of every tree are labelled, and occurrences in different trees
are distinct copies. The fractional input is used solely through
capacities rounded down at scale 2m. -/

noncomputable section
namespace ThinTrees

variable {n m : ℕ}

def Graph.crossing (H : Graph n m) {k : ℕ} (part : Fin n → Fin k) :=
  Finset.univ.filter fun e => part (H.src e) ≠ part (H.dst e)

theorem Graph.partition_tree (H : Graph n m) {T : Finset (Fin m)} (hT : T ∈ H.trees)
    {k : ℕ} (part : Fin n → Fin (k+1)) (hs : Function.Surjective part) :
    k ≤ (T ∩ H.crossing part).card := by
  let G : Graph (k+1) m := ⟨part ∘ H.src, part ∘ H.dst⟩
  apply Frame.connected_card G
  intro s h
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨u,rfl⟩ := hs a
  obtain ⟨v,rfl⟩ := hs b
  obtain ⟨e,he,hcut⟩ := hT.1 (s ∘ part) ⟨u,v,hab⟩
  exact ⟨e,Finset.mem_inter.mpr ⟨he,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun heq => hcut (congrArg s heq)⟩⟩,hcut⟩

theorem Graph.partition_poly (H : Graph n m) {x : EdgeVec m} (hx : x ∈ H.poly)
    {k : ℕ} (part : Fin n → Fin (k+1)) (hs : Function.Surjective part) :
    (k : ℝ) ≤ ∑ e ∈ H.crossing part, x e := by
  let l := costMap (incidence (H.crossing part))
  have hsub : incidence '' H.trees ⊆ l ⁻¹' Set.Ici (k : ℝ) := by
    rintro _ ⟨T,hT,rfl⟩
    change (k : ℝ) ≤ cost _ _
    rw [cost_indicator, incidence_sum]
    exact_mod_cast H.partition_tree hT part hs
  rw [← cost_indicator]
  exact convexHull_min hsub ((convex_Ici (𝕜 := ℝ) (k : ℝ)).linear_preimage l) hx

/-- The integer Nash-Williams–Tutte theorem, stated for capacities.
A labelling of copies exists exactly when the total number of uses of
each edge is at most its capacity. -/
def TreePackingTheorem : Prop :=
  ∀ {n m : ℕ} (H : Graph n m) (cap : Fin m → ℕ) (b : ℕ),
    (∀ k : ℕ, ∀ part : Fin n → Fin (k+1), Function.Surjective part →
      b * k ≤ ∑ e ∈ H.crossing part, cap e) →
    ∃ T : Fin b → Finset (Fin m), (∀ i, T i ∈ H.trees) ∧
      ∀ e, ∑ i, mark (T i) e ≤ cap e

def copies (x : EdgeVec m) (e : Fin m) := ⌊2 * (m : ℝ) * x e⌋₊

theorem copies_le (x : EdgeVec m) (h : ∀ e, 0 ≤ x e) (e : Fin m) :
    (copies x e : ℝ) ≤ 2 * (m : ℝ) * x e :=
  Nat.floor_le (mul_nonneg (by positivity) (h e))

theorem Graph.total_copies (G : Graph (n+1) m) {x : EdgeVec m} (hx : x ∈ G.poly) :
    ∑ e, copies x e ≤ 2 * m * n := by
  let l := costMap (fun _ : Fin m => 1)
  have hsub : incidence '' G.trees ⊆ l ⁻¹' Set.Iic (n : ℝ) := by
    rintro _ ⟨T,ht,rfl⟩
    change cost (fun _ => 1) (incidence T) ≤ (n : ℝ)
    simp [cost, incidence, Frame.tree_card G ht]
  have hsum : (∑ e, x e) ≤ (n : ℝ) := by
    have h : cost (fun _ => 1) x ≤ (n : ℝ) :=
      convexHull_min hsub ((convex_Iic (𝕜 := ℝ) (n : ℝ)).linear_preimage l) hx
    simpa [cost] using h
  have hh : (∑ e, (copies x e : ℝ)) ≤ 2 * (m : ℝ) * n := by
    calc
      _ ≤ ∑ e, 2 * (m : ℝ) * x e := Finset.sum_le_sum fun e _ => copies_le x (G.nonneg hx) e
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  exact_mod_cast hh

def Pack (G : Graph n m) (x : EdgeVec m) (t : ℕ) := Fin t → ↥(G.faceBases x)

def Pack.usage {G : Graph n m} {x : EdgeVec m} {t : ℕ} (T : Pack G x t) (e : Fin m) :=
  ∑ i, mark (T i).val e

def Pack.load {G : Graph n m} {x : EdgeVec m} {t : ℕ} (T : Pack G x t) (s : Fin n → Bool) :=
  ∑ e ∈ G.cut s, (T.usage e : ℝ)

/-- Required output of the tight-set decomposition. The edge map is
injective across all quotients. Its image need not include zero entries.
The gluing condition states that choosing a tree in each quotient works
for every tight constraint, including those never explicitly split. -/
structure Product (G : Graph n m) (x : EdgeVec m) where
  q : ℕ
  nv : Fin q → ℕ
  ne : Fin q → ℕ
  H : ∀ i, Graph (nv i) (ne i)
  label : (Σ i, Fin (ne i)) ↪ Fin m
  feasible : ∀ i, (fun e => x (label ⟨i,e⟩)) ∈ (H i).poly
  glue : ∀ T : ∀ i, Finset (Fin (ne i)), (∀ i, T i ∈ (H i).trees) →
    ∃ U ∈ G.faceBases x, ∀ e ∈ U, ∃ i, ∃ f ∈ T i, label ⟨i,f⟩ = e

variable {G : Graph n m} {x : EdgeVec m}

theorem Product.capacity (P : Product G x) (i : Fin P.q) (k : ℕ)
    (part : Fin (P.nv i) → Fin (k+1)) (hs : Function.Surjective part) :
    m * k ≤ ∑ e ∈ (P.H i).crossing part, copies x (P.label ⟨i,e⟩) := by
  classical
  by_cases h0 : k = 0
  · simp [h0]
  let S := (P.H i).crossing part
  have hsize : S.card ≤ m := by
    have hinj : Function.Injective (fun e => P.label ⟨i,e⟩) :=
      fun _ _ h => (Sigma.mk.inj (P.label.injective h)).2 |> eq_of_heq
    have := Fintype.card_le_of_injective _ hinj
    exact (Finset.card_le_univ S).trans (by simpa using this)
  have hxk := (P.H i).partition_poly (P.feasible i) part hs
  have hh : 2 * (m : ℝ) * k ≤ (∑ e ∈ S, (copies x (P.label ⟨i,e⟩) : ℝ)) + S.card := by
    refine (mul_le_mul_of_nonneg_left hxk (by positivity : 0 ≤ 2 * (m : ℝ))).trans ?_
    rw [Finset.mul_sum]
    have ht := Finset.sum_le_sum (s := S) (fun e _ =>
      (Nat.lt_floor_add_one (2 * (m : ℝ) * x (P.label ⟨i,e⟩))).le)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, copies] using ht
  have hnat : 2*m*k ≤ (∑ e ∈ S, copies x (P.label ⟨i,e⟩)) + S.card := by exact_mod_cast hh
  have hmk : m ≤ m*k := Nat.le_mul_of_pos_right m (by omega)
  change m*k ≤ ∑ e ∈ S, copies x (P.label ⟨i,e⟩)
  rw [Nat.mul_assoc] at hnat
  omega

theorem Product.initial (P : Product G x) (nw : TreePackingTheorem) :
    ∃ T : Pack G x m, ∀ e, T.usage e ≤ copies x e := by
  classical
  choose U hU hu using fun i => nw (P.H i) (fun e => copies x (P.label ⟨i,e⟩)) m (P.capacity i)
  choose T hT ht using fun j => P.glue (fun i => U i j) (fun i => hU i j)
  refine ⟨fun j => ⟨T j,hT j⟩, ?_⟩
  intro e
  change (∑ j, mark (T j) e) ≤ copies x e
  by_cases h : ∃ j, e ∈ T j
  · obtain ⟨j,hj⟩ := h
    obtain ⟨i,f,_,rfl⟩ := ht j e hj
    refine le_trans (Finset.sum_le_sum ?_) (hu i f)
    intro b _
    by_cases heb : P.label ⟨i,f⟩ ∈ T b
    · obtain ⟨i',f',hf',heq⟩ := ht b _ heb
      have he := P.label.injective heq
      cases he
      exact le_of_eq (by simp [mark,heb,hf'])
    · simp [mark,heb]
  · push Not at h
    simp [mark,h]

end ThinTrees
