module

public import ThinTrees.RuntimeDeletionSets

@[expose] public section

/-! # Choosing the cluster colors by conditional expectation

Store exactly one bit per processed cluster, including the initial
unclaimed cluster. A label at least the current list length is still
uncolored. Thus one pass of the machine implements both trials of
the next color using the integer scores from the proof.
-/

namespace ThinTrees.Runtime.Deletion.Round
open Site.Demand
open Turing.MultiTapeTM ComputableInPolyTime
open LeafLP (encPair)

def colorScore (w : List Bool) (p : ℕ × ℕ) :=
  if w.length ≤ p.1 ∨ w.length ≤ p.2 then 1
  else if w.getD p.1 false ≠ w.getD p.2 false then 2 else 0

def total (ps : List (ℕ × ℕ)) (w : List Bool) := (ps.map (colorScore w)).sum

def paintStep (ps : List (ℕ × ℕ)) (w : List Bool) :=
  w ++ [decide (total ps (w ++ [false]) ≤ total ps (w ++ [true]))]

def paint (ps : List (ℕ × ℕ)) (k : ℕ) := (paintStep ps)^[k] []

section Time

variable {X : Type} {enc : X ↪ List Bool}
  {ps : X → List (ℕ × ℕ)} {w : X → List Bool} {k : X → ℕ}

theorem colorScore_time : ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ) =>
    colorScore p.1 p.2) (encProd encBits encPair) encUnary := by
  have hw := fst encBits encPair
  have hp := snd encBits encPair
  have hn := length_bits.comp hw
  have ht := decide_or (unary_le' hn hp.fst') (unary_le' hn hp.snd')
  have hu := decide_ne (bitsGetDWithInput hw hp.fst' false) (bitsGetDWithInput hw hp.snd' false)
  exact ite_decide ht (const 1) (ite_decide hu (const 2) (const 0))

theorem total_time (hp : ComputableInPolyTime ps enc encPairs)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => total (ps x) (w x)) enc encUnary :=
  by
    have hh := (flatMapWith (replicate colorScore_time (const (encOut := encUnary) 0)) hw hp).length_list'
    simpa only [List.length_flatMap,List.map_map,Function.comp_def,List.length_replicate,total] using hh

theorem paintStep_time : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool =>
    paintStep p.1 p.2) (encProd encPairs encBits) encBits := by
  have hp := fst encPairs encBits
  have hw := snd encPairs encBits
  have ht := unary_le' (total_time hp (bitsAppend hw (const [false])))
    (total_time hp (bitsAppend hw (const [true])))
  exact bitsAppend hw (bitsCons ht (const []))

theorem paint_length (l : List (ℕ × ℕ)) (n : ℕ) : (paint l n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold paint at *
    rw [Function.iterate_succ_apply']
    simp [paintStep,ih]

theorem paint_time (hp : ComputableInPolyTime ps enc encPairs)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => paint (ps x) (k x)) enc encBits := by
  refine iterateWith (step := paintStep) hp hk (const []) paintStep_time hk.polyBounded ?_
  intro x i hi
  exact (paint_length _ _).le.trans hi

end Time

variable {d N : ℕ}

def tag : Option (Fin d) → ℕ
  | none => 0
  | some i => i.val+1

theorem tag_injective : Function.Injective (tag (d := d)) := by
  rintro (_|i) (_|j) h <;> simp [tag,Fin.val_inj] at h ⊢ ; assumption

def Pairs (J : Finset (Fin N)) (f g : Fin N → Option (Fin d)) :=
  (enum J).map fun i => (tag (f i),tag (g i))

def Matches (w : List Bool) (h : Option (Fin d) → Bool) : Prop :=
  ∀ i, tag i < w.length → w.getD (tag i) false = h i

theorem Matches.extend {w : List Bool} {h : Option (Fin d) → Bool} (hw : Matches w h)
    {a : Option (Fin d)} (ha : tag a = w.length) (b : Bool) :
    Matches (w ++ [b]) (Function.update h a b) := by
  intro i hi
  by_cases he : i = a
  · subst i
    simp [ha,List.getD_eq_getElem?_getD]
  have hne := mt tag_injective.eq_iff.mp he
  rw [ha] at hne
  simp only [List.length_append,List.length_singleton] at hi
  have hlt : tag i < w.length := by omega
  rw [Function.update_of_ne he,← hw i hlt]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]

variable (J : Finset (Fin N)) (f g : Fin N → Option (Fin d))

theorem total_spec (S : Finset (Option (Fin d))) (w : List Bool) (h : Option (Fin d) → Bool)
    (hw : Matches w h) (hs : ∀ i, i ∈ S ↔ w.length ≤ tag i) :
    total (Pairs J f g) w = Paint.value2 J f g S h := by
  rw [total,Pairs,List.map_map,← List.sum_toFinset _ (enum_nodup _),enum_toFinset,Paint.value2]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,colorScore,Paint.score2,hs]
  split
  · rfl
  rename_i hn
  rw [hw _ (lt_of_not_ge (fun h => hn (.inl h))),hw _ (lt_of_not_ge (fun h => hn (.inr h)))]

theorem paint_spec (l : List (Option (Fin d))) (w : List Bool) (h : Option (Fin d) → Bool)
    (hw : Matches w h) (ho : l.map tag = List.range' w.length l.length)
    (hs : ∀ i, i ∈ l ↔ w.length ≤ tag i) :
    Matches ((paintStep (Pairs J f g))^[l.length] w) (Paint.paint J f g l h) := by
  induction l generalizing w h with
  | nil => exact hw
  | cons a l ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ho
    obtain ⟨ha,ho⟩ := ho
    have htail (i) : i ∈ l ↔ w.length+1 ≤ tag i := by
      constructor
      · intro hi
        have hm := List.mem_map_of_mem (f := tag) hi
        rw [ho] at hm
        obtain ⟨_,_,hi⟩ := List.mem_range'.mp hm
        omega
      intro ht
      exact (List.mem_cons.mp ((hs i).mpr (by omega))).resolve_left (by
        intro he; subst i; omega)
    have ht (i) : i ∈ (a::l).toFinset.erase a ↔ w.length+1 ≤ tag i := by
      simp only [Finset.mem_erase,List.mem_toFinset,hs,ne_eq,← tag_injective.eq_iff,ha]
      omega
    have hv (b) := total_spec J f g ((a::l).toFinset.erase a) _ _
      (hw.extend ha b) (fun i => by simpa using ht i)
    rw [List.length_cons,Function.iterate_succ_apply,Paint.paint]
    unfold paintStep
    rw [hv,hv]
    exact ih _ _ (hw.extend ha (Paint.nextColor J f g (a::l).toFinset h a))
      (by simpa using ho) (fun i => by simpa using htail i)

theorem paint_result (i : Option (Fin d)) :
    (paint (Pairs J f g) (d+1)).getD (tag i) false =
      Paint.paint J f g (Rounding.colorOrder d) (fun _ => false) i := by
  have hl : (Rounding.colorOrder d).length = d+1 := by simp [Rounding.colorOrder]
  have ho : (Rounding.colorOrder d).map tag = List.range' 0 (d+1) := by
    apply List.ext_getElem (by simp [hl])
    rintro (_|k) hi hj
    · rfl
    simp [Rounding.colorOrder,tag]
  have hs := paint_spec J f g (Rounding.colorOrder d) [] (fun _ => false) (by simp [Matches])
    (by rw [hl]; exact ho) (fun i => by cases i <;> simp [Rounding.colorOrder])
  rw [hl] at hs
  exact hs i (by change tag i < (paint _ _).length; rw [paint_length]; cases i <;> simp [tag])

end ThinTrees.Runtime.Deletion.Round
