module

public import ThinTrees.RuntimePrizeWalk

@[expose] public section

/-! # The ordered path and exact objective bound

Zip the endpoint order with its tail. Each pair represents one
increasing path edge, including each of the adjacent positions exactly
once. The objective uses the resulting path length.
-/

namespace ThinTrees.Runtime.PrizePath
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset PrizeAlgorithm PrizeWalk

abbrev Pair := Token × Token
abbrev encPair := encProd encToken encToken

def path (l : List Token) := l.zip l.tail

def objective (b : ℕ) (O : List Bool) (l : List Token) (ε : ℚ) :=
  1 + 3 * ((Augmentation.edges O).length : ℚ) +
    2 * ((b:ℚ) / ε^20) * ((path l).length : ℚ)

theorem path_time : ComputableInPolyTime path (encList encToken) (encList encPair) :=
  (ComputableInPolyTime.zip encToken encToken).comp
    (id'.prod (ComputableInPolyTime.tail (encA := encToken)))

theorem objective_time {X : Type} {enc : X ↪ List Bool}
    {b : X → ℕ} {O : X → List Bool} {l : X → List Token} {ε : X → ℚ}
    (hb : ComputableInPolyTime b enc encNat)
    (ho : ComputableInPolyTime O enc encBits)
    (hl : ComputableInPolyTime l enc (encList encToken))
    (he : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun x => objective (b x) (O x) (l x) (ε x)) enc encRat := by
  have hn := rat_natCast.comp (unary_to_binary.comp (Augmentation.edges_time.comp ho).length_list')
  have hk := rat_natCast.comp (unary_to_binary.comp (path_time.comp hl).length_list')
  have hc := rat_div' (rat_natCast.comp hb) (rat_pow' he (const 20))
  exact rat_add' (rat_add' (const 1) (rat_mul' (const 3) hn)) (rat_mul' (rat_mul' (const 2) hc) hk)

theorem path_length (l : List Token) : (path l).length = l.length-1 := by
  rw [path,List.length_zip,List.length_tail,min_eq_right (Nat.sub_le _ _)]

variable {m : ℕ} {O : Label m} {l : List (Ends m)}

def edge (ij : (↥O × Bool) × (↥O × Bool)) : Pair :=
  (token (Active.embed ij.1),token (Active.embed ij.2))

theorem edge_injective : Function.Injective (edge (O := O)) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨i,j⟩,⟨k,r⟩⟩
  simp [edge,token,Active.embed,Fin.val_inj]

theorem path_nodup (hl : ListsPairs O l) : (path (l.map token)).Nodup := by
  apply List.Nodup.of_map Prod.snd
  rw [path,List.map_snd_zip (by simp)]
  exact (hl.1.map token_injective).sublist (List.tail_sublist _)

private lemma mem_iff (t : Pair) :
    t ∈ path (l.map token) ↔
      ∃ i, ∃ h : i+1 < l.length, (token l[i],token l[i+1]) = t := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,rfl⟩
    have hh := h
    rw [path_length,List.length_map] at hh
    exact ⟨i,by omega,by simp only [path,List.getElem_zip,List.getElem_tail,List.getElem_map]⟩
  rintro ⟨i,h,rfl⟩
  refine ⟨i,by rw [path_length,List.length_map]; omega,?_⟩
  simp only [path,List.getElem_zip,List.getElem_tail,List.getElem_map]

theorem mem_path (hl : ListsPairs O l) (t : Pair) :
    t ∈ path (l.map token) ↔ ∃ ij ∈ Active.path (Active.inputOrder hl), edge ij = t := by
  rw [mem_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    let u : ↥O × Bool := (⟨l[i].1,(hl.2 _).mp (List.getElem_mem (n := i) (by omega))⟩,l[i].2)
    let v : ↥O × Bool := (⟨l[i+1].1,(hl.2 _).mp (List.getElem_mem h)⟩,l[i+1].2)
    have hu : Active.embed u = l[i] := rfl
    have hv : Active.embed v = l[i+1] := rfl
    refine ⟨(u,v),?_,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change l.idxOf (Active.embed u) + 1 = l.idxOf (Active.embed v)
    rw [hu,hv,hl.1.idxOf_getElem,hl.1.idxOf_getElem]
  rintro ⟨⟨u,v⟩,h,rfl⟩
  have h : l.idxOf (Active.embed u) + 1 = l.idxOf (Active.embed v) := (Finset.mem_filter.mp h).2
  have hu := List.idxOf_lt_length_iff.mpr ((hl.2 (Active.embed u)).mpr u.1.property)
  have hv := List.idxOf_lt_length_iff.mpr ((hl.2 (Active.embed v)).mpr v.1.property)
  refine ⟨l.idxOf (Active.embed u),by omega,?_⟩
  have h₁ : l[l.idxOf (Active.embed u)] = Active.embed u := List.idxOf_get hu
  have h₂ : l[l.idxOf (Active.embed u)+1] = Active.embed v := by
    simp only [h]
    exact List.idxOf_get hv
  rw [h₁,h₂]
  rfl

theorem path_card (hl : ListsPairs O l) :
    (Active.path (Active.inputOrder hl)).card = l.length - 1 := by
  rw [← Finset.card_range (l.length - 1)]
  let f := Active.inputOrder hl
  have hh := Active.endpoint_length hl
  apply Finset.card_bij (fun ij _ => (f ij.1).val)
  · intro ij hij
    rw [mem_range,hh]
    have h : (f ij.1).val + 1 = (f ij.2).val := (mem_filter.mp hij).2
    omega
  · intro a ha b hb h
    have ha' : (f a.1).val + 1 = (f a.2).val := (mem_filter.mp ha).2
    have hb' : (f b.1).val + 1 = (f b.2).val := (mem_filter.mp hb).2
    exact Prod.ext (f.injective (Fin.ext h)) (f.injective (Fin.ext (by omega)))
  intro i hi
  rw [mem_range,hh] at hi
  refine ⟨(f.symm ⟨i,by omega⟩, f.symm ⟨i+1,by omega⟩),?_,?_⟩ <;>
    simp [Active.path,f]

theorem objective_eq (hl : ListsPairs O l) (b : ℕ) (ε : ℚ) :
    objective b (maskOf O) (l.map token) ε =
      Presentation.objective (Active.inputOrder hl) b ε := by
  simp only [objective,Augmentation.edges_mask,List.length_map,Finset.length_sort,
    path_length,Presentation.objective,Fintype.card_coe,path_card]

end ThinTrees.Runtime.PrizePath
