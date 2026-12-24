module

public import ThinTrees.RuntimeEntropyBisect
public import ThinTrees.PrizeProgram

@[expose] public section

/-! # Computing the scale bins of the midpoint program

Enumerate the integer interval starting at the negative denominator
width minus the ceiling logarithm of the scale. Represent the exponent
j by the difference of two unary counters when forming its power of
two. Both counters are polynomially bounded even for an arbitrary
binary rational accuracy input. -/

namespace ThinTrees.Runtime.PrizeBins
open PrizeAlgorithm.Presentation
open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)

abbrev Bin := ℤ × ℚ
abbrev encBin := encProd encIntBin encRat

def denWidth (w : List ℚ) := w.foldl (fun k q => max k q.den.size) 0

def slot (h i : ℕ) : Bin := ((i:ℤ) - h, (2:ℚ)^i / 2^h)

def accepts (ε l v : ℚ) :=
  let a := max l (v / (2 * scale ε))
  decide (a < 2*l) && decide (a ≤ 2)

def candidates (w : List ℚ) (ε : ℚ) :=
  let h := denWidth w + depth ε
  ((List.range (h+2)).map (slot h)).filter fun b => w.any (accepts ε b.2)

def generate (w : List ℚ) (ε : ℚ) :=
  (candidates w ε).map fun b => (b.1,ε / (4 * scale ε * b.2))

section Time
variable {X : Type} {enc : X ↪ List Bool} {ε l v : X → ℚ}
  {w : X → List ℚ} {h i : X → ℕ}

theorem denWidth_time : ComputableInPolyTime denWidth encVec encUnary := by
  have hq := snd encUnary encRat
  have hs := unary_max.comp ((fst encUnary encRat).prod (binary_size.comp (rat_den.comp hq)))
  refine foldl_inv (step := fun k q => max k q.den.size)
    (encA := encRat) id' (const 0) hs
    (fun z k => k ≤ (encVec z).length) (fun _ => Nat.zero_le _) ?_
    (encoding_length encVec).polyBounded (fun z k h => by simpa using h)
  intro z k q hq hk
  have hl := List.le_sum_of_mem
    ((List.mem_map (f := fun a => (encRat a).length)).mpr ⟨q,hq,rfl⟩)
  refine max_le hk (le_trans ?_ (hl.trans (sum_length_le_length_encList encRat z)))
  rw [length_encRat]
  omega

theorem scale_time : ComputableInPolyTime scale encRat encRat :=
  rat_div' (const 4) (rat_pow' id' (const 2))

theorem clog_time : ComputableInPolyTime (Nat.clog 2) encNat encUnary := by
  refine (binary_size.comp (binary_sub' id' (const 1))).of_enc_eq fun n => ?_
  apply congrArg encUnary
  change Nat.clog 2 n = (n-1).size
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.size_le]
  have := Nat.one_le_two_pow (n := k)
  omega

theorem depth_time : ComputableInPolyTime depth encRat encUnary :=
  clog_time.comp (RuntimeThreshold.ceil_time.comp (rat_mul' (const 4) scale_time))

theorem slot_time (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => slot (h x) (i x)) enc encBin :=
  (intBin_sub' (intBin_natCast_unary.comp hi) (intBin_natCast_unary.comp hh)).prod
    (rat_div' (rat_pow' (const 2) hi) (rat_pow' (const 2) hh))

theorem accepts_time (he : ComputableInPolyTime ε enc encRat)
    (hl : ComputableInPolyTime l enc encRat) (hv : ComputableInPolyTime v enc encRat) :
    ComputableInPolyTime (fun x => accepts (ε x) (l x) (v x)) enc encBool := by
  have hb := rat_div' hv (rat_mul' (const 2) (scale_time.comp he))
  have ha := ite_decide (rat_le' hl hb) hb hl
  simp only [accepts,max_def]
  exact bool_and' (rat_lt' ha (rat_mul' (const 2) hl)) (rat_le' ha (const 2))

theorem candidates_time (hw : ComputableInPolyTime w enc encVec)
    (he : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun x => candidates (w x) (ε x)) enc (encList encBin) := by
  have hh := unary_add' (denWidth_time.comp hw) (depth_time.comp he)
  have hs := listTabulate (g := fun i => slot (denWidth (w i) + depth (ε i)))
    (unary_add' hh (const 2)) (slot_time (hh.comp (fst _ _)) (snd _ _))
  have hp := fst enc encBin
  have hq := snd enc encBin
  have ht := fst (encProd enc encBin) encRat
  have hy := anyWithInput (test := fun i : X × Bin => accepts (ε i.1) i.2.2) (hw.comp hp)
    (accepts_time ((he.comp hp).comp ht) (hq.snd'.comp ht) (snd _ _))
  have hf := filterWithInput (test := fun i (b : Bin) => (w i).any (accepts (ε i) b.2)) hs (by simpa only [Function.comp_def] using hy)
  simpa only [candidates,Function.comp_def] using hf

theorem generate_time (hw : ComputableInPolyTime w enc encVec)
    (he : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun x => generate (w x) (ε x)) enc (encList encBin) := by
  have hv := he.comp (fst enc encBin)
  have hb := snd enc encBin
  unfold generate
  apply mapWithInput (candidates_time hw he)
  exact hb.fst'.prod (rat_div' hv (rat_mul' (rat_mul' (const 4) (scale_time.comp hv)) hb.snd'))

end Time

theorem slot_eq (h i : ℕ) : slot h i = ((i:ℤ)-h,(2:ℚ)^((i:ℤ)-h)) := by
  simp [slot,zpow_sub₀ (by decide : (2:ℚ) ≠ 0)]

theorem generate_nodup (w : List ℚ) (ε : ℚ) : ((generate w ε).map Prod.fst).Nodup := by
  have hd (h : ℕ) : (((List.range (h+2)).map (slot h)).map Prod.fst).Nodup := by
    rw [List.map_map]
    apply List.Nodup.map _ List.nodup_range
    intro i j hij
    simp only [Function.comp_def,slot] at hij
    omega
  simp only [generate,candidates,List.map_map,Function.comp_def]
  exact (hd _).sublist ((List.filter_sublist).map Prod.fst)

section Correctness
variable {E : Type} [Fintype E] {n : ℕ} (w : E → ℚ) (e : Fin n ≃ E) (ε : ℚ)

theorem denWidth_eq : denWidth (List.ofFn (w ∘ e)) = width w := by
  have hh (a : List ℚ) (k b : ℕ) :
      a.foldl (fun r q => max r q.den.size) k ≤ b ↔ k ≤ b ∧ ∀ q ∈ a, q.den.size ≤ b := by
    induction a generalizing k with
    | nil => simp
    | cons q l ih => simp [ih,max_le_iff,and_assoc]
  apply eq_of_forall_ge_iff
  intro b
  simp only [denWidth,hh,Nat.zero_le,true_and,List.mem_ofFn,Function.comp_def,
    width,Finset.sup_le_iff,Finset.mem_univ,forall_const]
  constructor
  · intro h i
    exact h (w i) ⟨e.symm i,by simp⟩
  · rintro h q ⟨i,rfl⟩
    exact h _

theorem generate_mem (j : ℤ) (v : ℚ) :
    (j,v) ∈ generate (List.ofFn (w ∘ e)) ε ↔ j ∈ bins w ε ∧ v = t ε j := by
  let h := width w + depth ε
  have ha (l : ℚ) : (List.ofFn (w ∘ e)).any (accepts ε l) = true ↔
      ∃ i, max l (w i/(2*scale ε)) < 2*l ∧ max l (w i/(2*scale ε)) ≤ 2 := by
    simp only [List.any_eq_true,List.mem_ofFn,Function.comp_def,accepts,Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      exact ⟨_,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨w i,⟨e.symm i,by simp⟩,hi⟩
  simp only [generate,candidates,denWidth_eq,List.mem_map,List.mem_filter,List.mem_range,ha,
    bins,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨b,⟨⟨i,hi,rfl⟩,ha⟩,he⟩
    rw [slot_eq] at he ha
    cases he
    refine ⟨⟨⟨by omega,by omega⟩,ha⟩,rfl⟩
  · rintro ⟨⟨⟨hl,hu⟩,hp⟩,rfl⟩
    let i := (j+h).toNat
    have hi : i < h+2 := by unfold i h; omega
    have he : (i:ℤ)-h = j := by unfold i h; omega
    exact ⟨(j,2^j),⟨⟨i,hi,by rw [slot_eq,he]⟩,hp⟩,rfl⟩

theorem generate_spec :
    ((generate (List.ofFn (w ∘ e)) ε).map Prod.fst).Nodup ∧
    ∀ j v, (j,v) ∈ generate (List.ofFn (w ∘ e)) ε ↔ j ∈ bins w ε ∧ v = t ε j :=
  ⟨generate_nodup _ _,generate_mem w e ε⟩

/-- The computed order itself supplies a numbering, with no extra sorting
or nonuniform information about the set of bins. -/
theorem generate_order :
    ∃ k : ℕ, ∃ b : Fin k ≃ ↥(bins w ε),
      generate (List.ofFn (w ∘ e)) ε = List.ofFn fun i => ((b i).val,t ε (b i).val) := by
  let l := generate (List.ofFn (w ∘ e)) ε
  have hg (i : Fin l.length) :
      (l.get i).1 ∈ bins w ε ∧ (l.get i).2 = t ε (l.get i).1 :=
    (generate_mem w e ε _ _).mp (List.get_mem l i)
  let u (i : Fin l.length) : ↥(bins w ε) := ⟨(l.get i).1,(hg i).1⟩
  have hi : Function.Injective u := by
    have hd := generate_nodup (List.ofFn (w ∘ e)) ε
    change (l.map Prod.fst).Nodup at hd
    have hp : Function.Injective (Prod.fst ∘ l.get) := by
      apply List.nodup_ofFn.mp
      rwa [← List.map_ofFn,List.ofFn_get]
    exact fun i j hij => hp (congrArg Subtype.val hij)
  have hs : Function.Surjective u := by
    intro j
    have hj : (j.val,t ε j.val) ∈ l := (generate_mem w e ε _ _).mpr ⟨j.property,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
    exact ⟨i,Subtype.ext (congrArg Prod.fst hi)⟩
  refine ⟨l.length,Equiv.ofBijective u ⟨hi,hs⟩,?_⟩
  refine (List.ofFn_get l).symm.trans (congrArg List.ofFn (funext fun i => ?_))
  exact Prod.ext rfl (hg i).2

end Correctness

/-- The base term ensures a nonempty minimum even when one list is empty. -/
def baseRadius (n : ℕ) :=
  1 / (1000 * (1 + ((n*2:ℕ) : ℚ) + 2 * n)^2)

def term (n : ℕ) (b : Bin) := (min (1:ℚ) b.2 / 8) / (4 * ((n*2:ℕ) : ℚ) + 4)

def radius (w : List ℚ) (ε : ℚ) :=
  ((w.map (fun v => v / 64)) ++ (generate w ε).map (term w.length)).foldl min
    (baseRadius w.length)

section Radius
variable {X : Type} {enc : X ↪ List Bool}

theorem minimum_time {q : X → ℚ} {l : X → List ℚ}
    (hq : ComputableInPolyTime q enc encRat)
    (hl : ComputableInPolyTime l enc encVec) :
    ComputableInPolyTime (fun i => (l i).foldl min (q i)) enc encRat := by
  have hp := fst encRat encRat
  have hv := snd encRat encRat
  have h : ComputableInPolyTime (fun p : ℚ × ℚ => min p.1 p.2)
      (encProd encRat encRat) encRat := by
    simp only [min_def]
    exact ite_decide (rat_le' hp hv) hp hv
  refine foldl_inv (step := min) hl hq h (fun i t => t = q i ∨ t ∈ l i) (fun _ => .inl rfl)
    ?_ (hq.polyBounded_length.add hl.polyBounded_length) ?_
  · intro i t b hb ht
    rcases le_total t b with htb|htb
    · rwa [min_eq_left htb]
    rw [min_eq_right htb]
    exact .inr hb
  intro i t ht
  rcases ht with rfl|ht
  · exact Nat.le_add_right _ _
  exact (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) _
    t ht).trans (Nat.le_add_left _ _)

theorem radius_time {w : X → List ℚ} {ε : X → ℚ}
    (hw : ComputableInPolyTime w enc encVec)
    (he : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun x => radius (w x) (ε x)) enc encRat := by
  have hn := length_list' hw
  have hk := rat_natCast.comp (unary_to_binary.comp (unary_mul' hn (const 2)))
  have hm := rat_natCast.comp (unary_to_binary.comp hn)
  have ha := rat_div' (const 1) (rat_mul' (const 1000)
    (rat_pow' (rat_add' (rat_add' (const 1) hk) (rat_mul' (const 2) hm)) (const 2)))
  have hp := (rat_div' (id' (encIn := encRat)) (const 64)).map.comp hw
  have hx := (snd enc encBin).snd'
  have hv := ite_decide (rat_le' (const 1) hx) (const 1) hx
  have ht := rat_div' (rat_div' hv (const 8))
    ((rat_add' (rat_mul' (const 4) hk) (const 4)).comp (fst enc encBin))
  have hb := mapWithInput (f := fun i => term (w i).length) (generate_time hw he)
    (by simp only [term,min_def]; exact ht)
  exact minimum_time ha (listAppend' hp hb)

theorem radius_eq {m : ℕ} {O : Finset (Fin m)} (w : ↥O → ℚ) {k : ℕ}
    (e : Fin k ≃ ↥O) (ε : ℚ) :
    radius (List.ofFn (w ∘ e)) ε = radiusQ w ε := by
  have hh (l : List ℚ) (q b : ℚ) :
      b ≤ l.foldl min q ↔ b ≤ q ∧ ∀ x ∈ l, b ≤ x := by
    induction l generalizing q with
    | nil => simp
    | cons x xs ih => simp [ih,le_min_iff,and_assoc]
  have hk : Fintype.card ↥O = k := by simpa only [Fintype.card_fin] using Fintype.card_congr e.symm
  apply eq_of_forall_le_iff
  intro b
  erw [radius,hh,radiusQ,Finset.le_min'_iff]
  simp only [radiiQ,Finset.forall_mem_insert,Finset.forall_mem_union,Finset.forall_mem_image,
    Finset.mem_univ,forall_const,List.length_ofFn,baseRadius,Fintype.card_prod,
    Fintype.card_bool,hk,List.forall_mem_append,List.forall_mem_map,List.mem_ofFn,Function.comp_def]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h i
      exact h (w i) ⟨e.symm i,by simp⟩
    · rintro h _ ⟨i,rfl⟩
      exact @h (e i)
  · constructor
    · intro h j
      exact h (j.val,t ε j.val) ((generate_mem w e ε _ _).mpr ⟨j.property,rfl⟩)
    · rintro h ⟨j,v⟩ hj
      obtain ⟨hb,rfl⟩ := (generate_mem w e ε j v).mp hj
      exact @h ⟨j,hb⟩

end Radius
end ThinTrees.Runtime.PrizeBins
