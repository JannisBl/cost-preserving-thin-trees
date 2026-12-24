module

public import ThinTrees.ExecFaceRecords

@[expose] public section

/-! # Finding a majority radius by an explicit binary computation

Test the observed distances, minimize among those passing the strict
majority test, then round up to a power of two. The last step uses
the reciprocal of the lower dyadic endpoint of the reciprocal.
-/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)
open RuntimeEntropy Marked.Instance

def peaks {α : Type} (l : List α) (v : α → ℚ) :=
  l.filter fun i => l.all fun j => decide (v j ≤ v i)

def eligible (l : List ℚ) :=
  l.filter fun x => decide (l.length < 2 * (l.filter fun y => decide (y ≤ x)).length)

def raise (x : ℚ) := if x = 0 then 0 else (Log.scale x⁻¹)⁻¹

def radius (l : List ℚ) :=
  raise ((peaks (eligible l) Neg.neg).headD 0)

theorem peaks_time {X α π : Type} {enc : X ↪ List Bool} {a : α ↪ List Bool} {e : π ↪ List Bool}
    {l : X → List α} {p : X → π} {v : π → α → ℚ}
    (hl : ComputableInPolyTime l enc (encList a))
    (hp : ComputableInPolyTime p enc e)
    (hv : ComputableInPolyTime (fun q => v q.1 q.2) (encProd e a) encRat) :
    ComputableInPolyTime (fun x => peaks (l x) (v (p x))) enc (encList a) := by
  unfold peaks
  apply filterWithInput hl
  have h := fst enc a
  apply allWithInput (hl.comp h)
  have z := fst (encProd enc a) a
  exact rat_le' (hv.comp ((hp.comp z.fst').prod (snd _ _)))
    (hv.comp ((hp.comp z.fst').prod z.snd'))

theorem eligible_time : ComputableInPolyTime eligible encVec encVec := by
  have h := fst encVec encRat
  have hl := filterWith (rat_le' (snd encRat encRat) (fst _ _)) (snd encVec encRat) h
  exact filterWithInput (encA := encRat) (test := fun (l : List ℚ) (x : ℚ) =>
    decide (l.length < 2 * (l.filter fun y => decide (y ≤ x)).length))
    id' (unary_lt' h.length_list' (unary_mul' (const 2) hl.length_list'))

theorem raise_time : ComputableInPolyTime raise encRat encRat :=
  ite_decide (rat_eq' id' (const 0)) (const 0) (rat_inv' (Log.scale_time.comp (rat_inv' id')))

theorem radius_time : ComputableInPolyTime radius encVec encRat :=
  raise_time.comp ((headD (0:ℚ)).comp
    (peaks_time (v := fun _ => Neg.neg) eligible_time id' (rat_neg' (snd _ _))))

theorem pick_peak {α : Type} (l : List α) (v : α → ℚ) (a : α) (hl : l ≠ []) :
    (peaks l v).headD a ∈ l ∧ ∀ j ∈ l, v j ≤ v ((peaks l v).headD a) := by
  classical
  have hh : l.toFinset.Nonempty := by simpa
  obtain ⟨i,hi,hm⟩ := l.toFinset.exists_max_image v hh
  have hw : i ∈ peaks l v := by
    simpa [peaks] using And.intro hi hm
  have hx : (peaks l v).headD a ∈ peaks l v := by
    cases h : peaks l v with
    | nil => rw [h] at hw; contradiction
    | cons => simp
  simpa only [peaks,List.mem_filter,List.all_eq_true,decide_eq_true_eq] using hx

theorem raise_eq {z : ℚ} (hz : 0 ≤ z) :
    (raise z : ℝ) = if (z : ℝ) = 0 then 0 else (2:ℝ)^Int.clog 2 (z:ℝ) := by
  rcases hz.eq_or_lt with h|hp
  · simp [raise,← h]
  have hp' : 0 < (z:ℝ) := by exact_mod_cast hp
  have hc : Int.clog 2 z = Int.clog 2 (z:ℝ) := by
    apply le_antisymm
    · rw [← Int.le_zpow_iff_clog_le (by decide : 1 < 2) hp]
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      simpa using Int.self_le_zpow_clog (by decide : 1 < 2) (z:ℝ)
    rw [← Int.le_zpow_iff_clog_le (by decide : 1 < 2) hp']
    have ht := (Rat.cast_le (K := ℝ)).mpr (Int.self_le_zpow_clog (by decide : 1 < 2) z)
    push_cast at ht
    simpa using ht
  rw [raise,ite_eq_right hp.ne',ite_eq_right hp'.ne',Log.scale_eq (inv_pos.mpr hp),
    Int.log_inv,hc,zpow_neg,inv_inv]
  push_cast
  rfl

theorem radius_eq {I : Type} [DecidableEq I] (l : List I) (hl : l.Nodup) (d : I → ℚ)
    (hd : ∀ i, 0 ≤ d i) :
    (radius (l.map d) : ℝ) = majorityRadius l.toFinset (fun i => (d i:ℝ)) := by
  by_cases hv : l = []
  · simp [hv,radius,peaks,eligible,raise,majorityRadius]
  let B := l.toFinset
  let D : I → ℝ := fun i => (d i:ℝ)
  let H := B.filter fun i => B.card < 2 * (B.filter fun j => D j ≤ D i).card
  have hn : B.Nonempty := by simpa [B] using hv
  have hh : H.Nonempty := by
    obtain ⟨i,hi,hm⟩ := B.exists_max_image D hn
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩⟩
    rw [Finset.filter_true_of_mem hm]
    have := Finset.card_pos.mpr hn
    omega
  have hc (x : I) :
      ((l.map d).filter (fun y => decide (y ≤ d x))).length =
        (B.filter fun j => D j ≤ D x).card := by
    rw [List.filter_map,List.length_map,
      ← List.toFinset_card_of_nodup (hl.filter _),List.toFinset_filter]
    simp [D,B]
  have he (z : ℚ) : z ∈ eligible (l.map d) ↔ ∃ i ∈ H, d i = z := by
    simp only [eligible,List.mem_filter,List.mem_map,decide_eq_true_eq,List.length_map]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,ht⟩
      rw [hc] at ht
      exact ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,by
        simpa only [B,List.toFinset_card_of_nodup hl] using ht⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    rw [hc]
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i,List.mem_toFinset.mp hi,rfl⟩,by
      simpa only [B,List.toFinset_card_of_nodup hl] using ht⟩
  have hg : eligible (l.map d) ≠ [] := by
    obtain ⟨i,hi⟩ := hh
    exact List.ne_nil_of_mem ((he _).mpr ⟨i,hi,rfl⟩)
  obtain ⟨ha,hm⟩ := pick_peak _ Neg.neg 0 hg
  obtain ⟨i,hi,hi'⟩ := (he _).mp ha
  have heq : (H.image D).min' (hh.image D) = (d i:ℝ) := by
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem D hi)) ?_
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp (Finset.min'_mem (H.image D) (hh.image D))
    rw [← hj']
    have hu := hm (d j) ((he _).mpr ⟨j,hj,rfl⟩)
    rw [← hi',neg_le_neg_iff] at hu
    unfold D
    exact_mod_cast hu
  rw [radius,← hi',raise_eq (hd i),majorityRadius]
  dsimp only
  rw [dite_eq_left hh,heq]

end ThinTrees.Runtime.Centers
