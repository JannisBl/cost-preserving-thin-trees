module

public import ThinTrees.RuntimeDeletion
public import ThinTrees.DemandAlgorithm

@[expose] public section

/-! # Ordered subsets and least minimizers for rounding a violation -/

namespace ThinTrees.Runtime.Deletion.Round
open Turing.MultiTapeTM ComputableInPolyTime
open Site.Demand
variable {d : ℕ}

def enum (S : Finset (Fin d)) := (List.finRange d).filter (fun i => decide (i ∈ S))
def ids (S : Finset (Fin d)) := (enum S).map Fin.val

@[simp] theorem mem_enum {S : Finset (Fin d)} {i : Fin d} : i ∈ enum S ↔ i ∈ S := by
  simp [enum]

@[simp] theorem enum_toFinset (S : Finset (Fin d)) : (enum S).toFinset = S := by ext; simp

theorem enum_nodup (S : Finset (Fin d)) : (enum S).Nodup := (List.nodup_finRange _).filter _

@[simp] theorem ids_length (S : Finset (Fin d)) : (ids S).length = S.card := by
  rw [ids,List.length_map,← List.toFinset_card_of_nodup (enum_nodup S),enum_toFinset]

@[simp] theorem mem_ids (S : Finset (Fin d)) (i : Fin d) : i.val ∈ ids S ↔ i ∈ S := by
  simp [ids,Fin.val_inj]

@[simp] theorem ids_univ (d : ℕ) : ids (Finset.univ : Finset (Fin d)) = List.range d := by
  simp [ids,enum]

theorem ids_filter (S : Finset (Fin d)) (p : ℕ → Bool) (q : Fin d → Prop)
    [DecidablePred q] (hp : ∀ i : Fin d, p i.val = true ↔ q i) :
    (ids S).filter p = ids (S.filter q) := by
  simp only [ids,enum,List.filter_map,List.filter_filter]
  congr 2
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [hp,and_comm]

theorem ids_range (p : ℕ → Bool) (q : Fin d → Prop)
    [DecidablePred q] (hp : ∀ i : Fin d, p i.val = true ↔ q i) :
    (List.range d).filter p = ids (Finset.univ.filter q) := by
  rw [← ids_univ]
  exact ids_filter _ p q hp

theorem ids_sum (S : Finset (Fin d)) (f : ℕ → ℚ) :
    ((ids S).map f).sum = ∑ i ∈ S, f i.val := by
  rw [ids,List.map_map,← List.sum_toFinset _ (enum_nodup S),enum_toFinset]
  rfl

def first {α : Type} [LinearOrder α] (L : List α) (f : α → ℚ) (fallback : α) :=
  (L.filter fun a => L.all fun b => decide (f a < f b ∨ (f a = f b ∧ a ≤ b))).getD 0 fallback

theorem first_eq {α : Type} [LinearOrder α] (L : List α) (f : α → ℚ) (fallback a : α)
    (ha : a ∈ L) (hf : ∀ b ∈ L, f a ≤ f b) (hh : ∀ b ∈ L, f a = f b → a ≤ b) :
    first L f fallback = a := by
  let p := fun a => L.all fun b => decide (f a < f b ∨ (f a = f b ∧ a ≤ b))
  have h : a ∈ L.filter p := by
    simp only [List.mem_filter,p,List.all_eq_true,decide_eq_true_eq]
    exact ⟨ha,fun b hb => (hf b hb).lt_or_eq.imp_right fun he => ⟨he,hh b hb he⟩⟩
  change (L.filter p).getD 0 fallback = a
  cases hl : L.filter p with
  | nil => rw [hl] at h; contradiction
  | cons b l =>
    have hb : b ∈ L.filter p := by rw [hl]; simp
    obtain ⟨hm,hmin⟩ := List.mem_filter.mp hb
    have he := of_decide_eq_true (List.all_eq_true.mp hmin _ ha)
    obtain ⟨he,hba⟩ := he.resolve_left (hf b hm).not_gt
    exact le_antisymm hba (hh b hm he.symm)

theorem first_ids (S : Finset (Fin d)) (h : S.Nonempty) (f : ℕ → ℚ) (g : Fin d → ℚ)
    (hg : ∀ i : Fin d, f i.val = g i) :
    first (ids S) f 0 = (Greedy.least S h g).val := by
  let j := Greedy.least S h g
  obtain ⟨hj,hmin⟩ := Greedy.least_spec S h g
  apply first_eq _ _ _ _ ((mem_ids S _).mpr hj)
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    rw [hg,hg]; exact hmin _ (mem_enum.mp hi)
  intro b hb he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  rw [hg,hg] at he
  have hjf : j ∈ S.filter (fun i => g i = S.inf' h g) := Finset.min'_mem _ _
  exact Finset.min'_le _ i (Finset.mem_filter.mpr
    ⟨mem_enum.mp hi,he.symm.trans (Finset.mem_filter.mp hjf).2⟩)

theorem first_time {α X : Type} [LinearOrder α] {enc : X ↪ List Bool} {e : α ↪ List Bool}
    {L : X → List α} {f : X → α → ℚ} (fallback : α)
    (hle : ComputableInPolyTime (fun p : α × α => decide (p.1 ≤ p.2)) (encProd e e) encBool)
    (hl : ComputableInPolyTime L enc (encList e))
    (hf : ComputableInPolyTime (fun p : X × α => f p.1 p.2) (encProd enc e) encRat) :
    ComputableInPolyTime (fun x => first (L x) (f x) fallback) enc e := by
  have hp := fst (encProd enc e) e
  have hb := snd (encProd enc e) e
  have ha := hf.comp hp
  have hfb := hf.comp (hp.fst'.prod hb)
  have htest := decide_or (rat_lt' ha hfb)
    (decide_and (rat_eq' ha hfb) (hle.comp (hp.snd'.prod hb)))
  have hs := allWith htest id' (hl.comp (fst enc e))
  exact listGetDWithInput (filterWith hs id' hl) (const 0) fallback

end ThinTrees.Runtime.Deletion.Round
