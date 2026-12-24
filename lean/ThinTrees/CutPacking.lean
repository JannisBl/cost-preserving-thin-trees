module

public import ThinTrees.StrongMachine
public import ThinTrees.RuntimeCopies

@[expose] public section

/-! # Zero-cost fractional rounding from the algorithmic strong thin tree theorem

We keep parallel records separate and omit loops. Scaling by 4m loses at most m
units to the floors on any cut. One saturated record already pays 2m. Thus a
single call on an explicit multigraph with at most 2m³ edges suffices. -/

namespace ThinTrees

def Graph.UnitCuts (G : Graph n m) (x : EdgeVec m) : Prop :=
  ∀ s, NontrivialCut s → 1 ≤ mass G s x

namespace Runtime.CutPacking
open Finset Marginal

variable {n m : ℕ} {G : Graph (n+1) m} {x : QVector m}

def scaled (x : QVector m) (e : Fin m) := 2 * x e
def cap (x : QVector m) (e : Fin m) := Copies.count (List.ofFn (scaled x)) e.val

lemma cap_eq (hnn : ∀ i, 0 ≤ real x i) (e : Fin m) :
    cap x e = min (2*m*m) ⌊4 * (m:ℝ) * real x e⌋₊ := by
  let z := scaled x e
  have hq : 0 ≤ z := mul_nonneg (by norm_num) (by exact_mod_cast
    (show (0:ℝ) ≤ (x e:ℝ) from hnn e))
  have hd : 0 < (z.den:ℚ) := by exact_mod_cast z.den_pos
  have he := (div_eq_iff hd.ne').mp z.num_div_den
  have hnum : 0 ≤ z.num := by exact_mod_cast (mul_nonneg hq hd.le).trans he.symm.le
  have hf : (z.den:ℚ) * z = z.num.natAbs := by
    rw [mul_comm, ← he, ← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
  have hc := copies_exact (real (scaled x)) e z.den_pos (p := z.num.natAbs)
    (by unfold real; exact_mod_cast hf)
  simp only [cap,Copies.count,lookup,List.length_ofFn]
  rw [← hc,copies]
  simp only [real,scaled,Rat.cast_mul,Rat.cast_ofNat]
  ring_nf

lemma cut_bound (hnn : ∀ i, 0 ≤ real x i)
    (hx : G.UnitCuts (real x))
    (s) (hs : NontrivialCut s) : 2*m ≤ ∑ e ∈ G.cut s, cap x e := by
  by_cases h : ∃ e ∈ G.cut s, 2*m ≤ cap x e
  · obtain ⟨e,he,hc⟩ := h
    exact hc.trans (single_le_sum (f := cap x) (fun _ _ => Nat.zero_le _) he)
  push Not at h
  have ha (e) (he : e ∈ G.cut s) : 4 * (m:ℝ) * real x e ≤ (cap x e : ℝ) + 1 := by
    have hc := h e he
    rw [cap_eq hnn] at hc ⊢
    have hm : 2*m ≤ 2*m*m := Nat.le_mul_of_pos_right _ (Fin.pos e)
    rw [min_eq_right (by omega : ⌊4 * (m:ℝ) * real x e⌋₊ ≤ 2*m*m)]
    exact (Nat.lt_floor_add_one _).le
  have hsum := sum_le_sum ha
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum
  have hc : ((G.cut s).card:ℝ) ≤ m := by exact_mod_cast (by simpa using card_le_univ (G.cut s) : (G.cut s).card ≤ m)
  have hlo := mul_le_mul_of_nonneg_left (hx s hs) (by positivity : 0 ≤ 4 * (m:ℝ))
  unfold ThinTrees.mass at hlo
  exact_mod_cast (show 2 * (m:ℝ) ≤ ∑ e ∈ G.cut s, (cap x e : ℝ) by linarith)

open Turing.MultiTapeTM ComputableInPolyTime OAI.StrongThinTree

def mult (q : Point) (e : ℕ) :=
  let a := q.1.2.getD e (0,0)
  if decide (a.1 = a.2) then 0 else Copies.count (q.2.map fun v => 2 * v) e

def labels (q : Point) :=
  (List.range q.2.length).flatMap fun e => (List.range (mult q e)).map fun _ => e

def build (q : Point) : StrongMachine.Data :=
  ((q.1.1,(labels q).map fun e => q.1.2.getD e (0,0)),max 1 (2*q.2.length))

def project (q : Point) (bits : List Bool) :=
  (List.range q.2.length).map fun e => (List.range (labels q).length).any fun j =>
    bits.getD j false && decide ((labels q).getD j 0 = e)

def reference (f : StrongMachine.Data → List Bool) (q : Point) := project q (f (build q))

theorem labels_length (q : Point) : (labels q).length ≤ 2*q.2.length^3 := by
  simp only [labels,List.length_flatMap,tabulate_eq,List.length_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin q.2.length, 2*q.2.length*q.2.length := by
      apply sum_le_sum
      intro e _
      unfold mult Copies.count
      simp only [List.length_map]
      split
      · exact Nat.zero_le _
      · exact min_le_left _ _
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; ring

theorem labels_time : ComputableInPolyTime labels encPoint (encList encUnary) := by
  have hp := fst encPoint encUnary
  have hi := snd encPoint encUnary
  have ha := listGetDWithInput hp.fst'.snd' hi (0,0)
  have hs := (rat_mul' (const 2) (id' (encIn := encRat))).map.comp hp.snd'
  have hc := Copies.count_time.comp (hs.prod (unary_to_binary.comp hi))
  have hm : ComputableInPolyTime (fun p : Point × ℕ => mult p.1 p.2)
      (encProd encPoint encUnary) encUnary :=
    (ha.fst'.decide_eq' ha.snd').ite (const 0) hc
  unfold labels
  apply flatMapWithInput (unary_range' (id' (encIn := encPoint)).snd'.length_list')
  apply listTabulate hm
  exact hi.comp (fst _ encUnary)

theorem build_time : ComputableInPolyTime build encPoint StrongMachine.encData := by
  have hp := id' (encIn := encPoint)
  have hk := unary_max.comp ((const 1).prod (unary_mul' (const 2) hp.snd'.length_list'))
  have hl := mapWithInput (f := fun q : Point => fun e => q.1.2.getD e (0,0)) labels_time
    (listGetDWithInput (fst encPoint encUnary).fst'.snd' (snd _ _) (0,0))
  exact (hp.fst'.fst'.prod hl).prod (unary_to_binary.comp hk)

theorem reference_time {f : StrongMachine.Data → List Bool}
    (ht : RunsInPolyTime StrongMachine.encData encBits f) :
    RunsInPolyTime encPoint encBits (reference f) := by
  have hb := (runs_iff.mp ht).comp build_time
  have hp := fst encPoint encUnary
  have hi := snd encPoint encUnary
  have ha := fst (encProd encPoint encUnary) encUnary
  have hj := snd (encProd encPoint encUnary) encUnary
  apply runs_iff.mpr
  unfold reference project
  apply mapToBitsWithInput (unary_range' (id' (encIn := encPoint)).snd'.length_list')
  apply anyWithInput (unary_range' (labels_time.length_list'.comp hp))
  exact bool_and' (bitsGetDWithInput (hb.comp (hp.comp ha)) hj false)
    ((listGetDWithInput (labels_time.comp (hp.comp ha)) hj 0).decide_eq' (hi.comp ha))

lemma mult_eq (e : Fin m) :
    mult (point G x) e.val = if G.src e = G.dst e then 0 else cap x e := by
  have hs : (List.ofFn x).map (fun v => 2*v) = List.ofFn (scaled x) := by
    rw [List.map_ofFn]; rfl
  simp only [point,graph,mult,lookup,Fin.val_inj,cap,hs,decide_eq_true_eq]

/-- The mask cannot select an edge of zero mass, regardless of the machine output. -/
theorem reference_support {f : StrongMachine.Data → List Bool} {T : Finset (Fin m)}
    (hnn : ∀ i, 0 ≤ real x i) (hT : reference f (point G x) = maskOf T) :
    ∀ e ∈ T, 0 < real x e := by
  intro e he
  have h := congrArg (fun bits => bits.getD e.val false) hT
  simp only [reference,project,show (point G x).2.length = m from List.length_ofFn,
    tabulate_eq,lookup,mask_lookup,he,decide_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.mem_range] at h
  obtain ⟨i,hi,_,h⟩ := h
  rw [List.getD_eq_getElem _ _ hi] at h
  have hm := List.mem_of_getElem h
  simp only [labels,List.mem_flatMap,List.mem_map,List.mem_range] at hm
  obtain ⟨a,_,j,hj,rfl⟩ := hm
  by_contra! hle
  have hz := le_antisymm hle (hnn e)
  simp [mult_eq,cap_eq hnn,hz] at hj

lemma labels_spec (G : Graph (n+1) m) (x : QVector m) :
    ∃ (l : ℕ) (u : Fin l → Fin m),
      labels (point G x) = List.ofFn (fun j => (u j).val) ∧
      (∀ j, G.src (u j) ≠ G.dst (u j)) ∧
      ∀ s, (∑ j, if u j ∈ G.cut s then 1 else 0 : ℕ) = ∑ e ∈ G.cut s, cap x e := by
  let L := (List.ofFn fun e : Fin m => List.replicate (mult (point G x) e.val) e).flatten
  refine ⟨L.length,L.get,?_,?_,?_⟩
  · have he := congrArg (List.map Fin.val) (List.ofFn_get L)
    rw [List.map_ofFn] at he
    refine Eq.trans ?_ he.symm
    unfold labels L
    rw [List.flatMap_def,show (point G x).2.length = m from List.length_ofFn,
        tabulate_eq,List.map_flatten,List.map_ofFn]
    simp only [Function.comp_def,List.map_replicate,List.map_const',List.length_range]
  · intro j
    have hj := List.get_mem L j
    rw [List.mem_flatten] at hj
    obtain ⟨a,ha,hj⟩ := hj
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨h,he⟩ := List.mem_replicate.mp hj
    rw [he]
    intro hl
    simp [mult_eq,hl] at h
  · intro s
    let w := fun e => if e ∈ G.cut s then 1 else 0
    have he := congrArg (fun l => (l.map w).sum) (List.ofFn_get L)
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def] at he
    refine he.trans ?_
    unfold L
    rw [List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_def,List.map_replicate,List.sum_replicate,smul_eq_mul]
    rw [Graph.cut,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : G.src e = G.dst e
    · simp [w,mult_eq,h]
    simp [w,mult_eq,h,Graph.cut]

variable {l : ℕ} {u : Fin l → Fin m}

def expanded (G : Graph (n+1) m) (u : Fin l → Fin m)
    (hu : ∀ j, G.src (u j) ≠ G.dst (u j)) : MultiGraph (n+1) l :=
  ⟨G.src ∘ u,G.dst ∘ u,hu⟩

lemma build_eq (hl : labels (point G x) = List.ofFn (fun j => (u j).val))
    (hu : ∀ j, G.src (u j) ≠ G.dst (u j)) :
    build (point G x) = StrongMachine.data (expanded G u hu) (max 1 (2*m)) := by
  rw [build,hl,List.map_ofFn]
  simp only [point,graph,List.length_ofFn,Function.comp_def,lookup]
  rfl

lemma project_eq (hl : labels (point G x) = List.ofFn (fun j => (u j).val))
    (A : Finset (Fin l)) :
    project (point G x) (maskOf A) = maskOf (A.image u) := by
  rw [project,hl,List.length_ofFn,show (point G x).2.length = m from List.length_ofFn,
    tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,decide_eq_true_eq,mem_image]
  constructor
  · rintro ⟨i,hi,h⟩
    let j : Fin l := ⟨i,List.mem_range.mp hi⟩
    rw [show i = j.val from rfl] at h
    exact ⟨j,by simpa [Fin.val_inj] using h⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨j.val,List.mem_range.mpr j.isLt,by simp [hj]⟩

def shore (s : Fin (n+1) → Bool) := univ.filter (fun v => s v = true)

lemma shore_proper {s : Fin (n+1) → Bool} (hs : NontrivialCut s) :
    (shore s).Nonempty ∧ shore s ≠ univ := by
  obtain ⟨a,b,h⟩ := hs
  have he (v) : v ∈ shore s ↔ s v = true := by simp [shore]
  cases ha : s a <;> cases hb : s b <;> simp [ha,hb] at h
  · exact ⟨⟨b,(he _).mpr hb⟩,fun ht => by have := (he a).mp (ht.symm ▸ mem_univ a); simp_all⟩
  · exact ⟨⟨a,(he _).mpr ha⟩,fun ht => by have := (he b).mp (ht.symm ▸ mem_univ b); simp_all⟩

lemma as_shore {S : Finset (Fin (n+1))} (ha : S.Nonempty) (hb : S ≠ univ) :
    ∃ s, NontrivialCut s ∧ S = shore s := by
  let s (v : Fin (n+1)) := decide (v ∈ S)
  obtain ⟨a,ha⟩ := ha
  have ⟨b,hb⟩ : ∃ b, b ∉ S := by
    by_contra! h
    exact hb (eq_univ_of_forall h)
  exact ⟨s,⟨a,b,by simp [s,ha,hb]⟩,by ext; simp [s,shore]⟩

lemma cut_eq (hu : ∀ j, G.src (u j) ≠ G.dst (u j))
    (A : Finset (Fin l)) (s : Fin (n+1) → Bool) :
    (expanded G u hu).cut A (shore s) = A.filter fun j => u j ∈ G.cut s := by
  ext i
  simp only [MultiGraph.cut,mem_filter,Graph.cut,mem_univ,true_and,shore,expanded,
    Function.comp_apply]
  cases s (G.src (u i)) <;> cases s (G.dst (u i)) <;> simp

lemma project_tree (hu : ∀ j, G.src (u j) ≠ G.dst (u j))
    {A : Finset (Fin l)} (hA : (expanded G u hu).SpanningTree A) : A.image u ∈ G.trees := by
  constructor
  · intro s hs
    obtain ⟨ha,hb⟩ := shore_proper hs
    obtain ⟨i,hi⟩ := hA.1 _ ha hb
    rw [cut_eq] at hi
    exact ⟨u i,mem_image_of_mem u (mem_filter.mp hi).1,
      (mem_filter.mp (mem_filter.mp hi).2).2⟩
  · intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have h := hA.2 j hj
    unfold MultiGraph.Connected at h
    push Not at h
    obtain ⟨S,ha,hb,hempty⟩ := h
    obtain ⟨s,hs,rfl⟩ := as_shore ha hb
    rw [cut_eq] at hempty
    have eq (i) (hi : i ∈ A) (he : u i ∈ G.cut s) : i = j := by
      by_contra hij
      exact (not_nonempty_iff_eq_empty.mpr hempty) ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨hij,hi⟩,he⟩⟩
    obtain ⟨i,hi⟩ := hA.1 _ ha hb
    rw [cut_eq] at hi
    obtain ⟨hi,hcross⟩ := mem_filter.mp hi
    obtain rfl := eq i hi hcross
    refine ⟨s,(mem_filter.mp hcross).2,?_⟩
    intro e he he'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    exact congrArg u (eq k hk (mem_filter.mpr ⟨mem_univ _,he'⟩))

theorem reference_spec {f : StrongMachine.Data → List Bool} {C : ℝ} (hC : 0 < C)
    (hf : ∀ {n m : ℕ} (H : MultiGraph n m) (k : ℕ), 1 ≤ n → 1 ≤ k → H.EdgeConnected k →
      ∃ T : Finset (Fin m), f (StrongMachine.data H k) = maskOf T ∧
        OAI.AlgorithmicThinTrees.ThinTree C k H T)
    (hnn : ∀ i, 0 ≤ real x i) (hx : G.UnitCuts (real x)) :
    ∃ T ∈ G.trees, reference f (point G x) = maskOf T ∧ G.Thin (2*C) (real x) T := by
  obtain ⟨l,u,hl,hu,hsum⟩ := labels_spec G x
  let H := expanded G u hu
  let k := max 1 (2*m)
  have hk : 1 ≤ k := le_max_left _ _
  have full (s) : (H.cut univ (shore s)).card = ∑ e ∈ G.cut s, cap x e := by
    rw [cut_eq,card_filter]
    exact hsum s
  have hc : H.EdgeConnected k := by
    intro S ha hb
    obtain ⟨s,hs,rfl⟩ := as_shore ha hb
    rw [full]
    have hm : 0 < m := by
      by_contra! h
      have hcut : G.cut s = ∅ := by
        apply card_eq_zero.mp
        have := card_le_univ (G.cut s)
        simpa [Nat.eq_zero_of_le_zero h] using this
      have hh := hx s hs
      norm_num [ThinTrees.mass,hcut] at hh
    exact (max_eq_right (by omega : 1 ≤ 2*m)).le.trans (cut_bound hnn hx s hs)
  obtain ⟨A,hfA,hA,hthin⟩ := hf H k (Nat.succ_pos _) hk hc
  refine ⟨A.image u,project_tree hu hA,?_,?_⟩
  · rw [reference,build_eq hl hu,hfA,project_eq hl]
  intro s hs
  obtain ⟨ha,hb⟩ := shore_proper hs
  have he : A.image u ∩ G.cut s = (H.cut A (shore s)).image u := by
    rw [cut_eq]
    ext e
    simp only [mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,he⟩
      exact ⟨j,⟨hj,he⟩,rfl⟩
    rintro ⟨j,⟨hj,he⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,he⟩
  rw [incidence_sum,he]
  refine (Nat.cast_le.mpr card_image_le).trans ((hthin _ ha hb).trans ?_)
  rw [full,Nat.cast_sum,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)]
  have hupp (e : Fin m) : (cap x e : ℝ) ≤ 2 * k * real x e := by
    rw [cap_eq hnn]
    refine (Nat.cast_le.mpr (min_le_right _ _)).trans
      ((Nat.floor_le (mul_nonneg (by positivity) (hnn e))).trans ?_)
    apply mul_le_mul_of_nonneg_right _ (hnn e)
    have h : (2:ℝ)*m ≤ k := by exact_mod_cast (le_max_right 1 (2*m))
    linarith
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => hupp e)) hC.le).trans ?_
  rw [← mul_sum]
  exact le_of_eq (by ring)

end Runtime.CutPacking
end ThinTrees
