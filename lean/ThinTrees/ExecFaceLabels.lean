module

public import ThinTrees.ExecFaceScale

@[expose] public section

/-! # Listing the retained labels in each color class

Flatten the active scales and retain the required color in each
residual center set. The resulting list supplies the order of marks
used by all later deterministic tie rules. -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Input encInput Key encKey key data active)
open LeafLP (Order encPair)
open Finset Form Form.Prices

def byColor (x : Input) (c : ℕ) (k : Key) : List Label :=
  ((group x k).filter fun z => decide (z.2 = c)).map fun z => (k,z.1)

def labels (x : Input) (c : ℕ) : List Label :=
  ((Deletion.Metric.active x).flatMap (byColor x c)).dedup

abbrev encJob := encProd encInput encUnary

theorem byColor_time : ComputableInPolyTime (fun p => byColor p.1.1 p.1.2 p.2)
    (encProd encJob encKey) (encList encLabel) := by
  have h := fst encJob encKey
  have hk := snd encJob encKey
  have hg := group_time.comp (h.fst'.prod hk)
  have he := (snd encUnary encPair).snd'.decide_eq' (fst encUnary encPair)
  have hf := filterWith he h.snd' hg
  exact mapWith ((fst encKey encPair).prod (snd encKey encPair).fst') hk hf

theorem labels_time : ComputableInPolyTime (fun p => labels p.1 p.2)
    encJob (encList encLabel) :=
  (flatMapWithInput (f := fun p : Input × ℕ => byColor p.1 p.2)
    (Deletion.Metric.active_time.comp (fst encInput encUnary)) byColor_time).dedup

def mark {n : ℕ} (u : Form.Prices.Label n) : Label := (key u.1,u.2.val)

theorem mark_injective {n : ℕ} : Function.Injective (mark (n := n)) := by
  rintro ⟨j,v⟩ ⟨i,w⟩ h
  obtain ⟨hj,hw⟩ := Prod.mk.inj h
  have hji : j = i := congrArg Prod.fst hj
  subst i
  exact congrArg (fun z : Vertex n => (⟨j,z⟩ : Form.Prices.Label n)) (Fin.ext hw)

theorem order_of_list {A B : Type} {f : A → B} (l : List B) (h : l.Nodup)
    (hi : Function.Injective f) (hl : ∀ q, q ∈ l ↔ ∃ a, f a = q) :
    ∃ u : Order A, l = u.elems.map f := by
  choose v hv using fun i : Fin l.length => (hl _).mp (l.get_mem i)
  have he : (List.ofFn v).map f = l := by
    rw [List.map_ofFn,show f ∘ v = l.get from funext hv,List.ofFn_get]
  have hd := List.Nodup.of_map f (he.symm ▸ h : ((List.ofFn v).map f).Nodup)
  have ha (a : A) : a ∈ List.ofFn v := by
    have hmem := (hl (f a)).mpr ⟨a,rfl⟩
    rw [← he,List.mem_map] at hmem
    obtain ⟨z,hz,hh⟩ := hmem
    exact hi hh ▸ hz
  exact ⟨⟨_,hd,ha⟩,he.symm⟩

section Spec
variable {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Prices.Data P} {Q : Blocks P}
  (L : Order P.Edge) (h : Represents R Q b) (hd : Tour.Metric (Prices.d Q))
  (ht : 0 < t) (c : Fin (Center.quotaQ t))

include h hd

theorem mem_byColor (j : ℤ) (q : Label) :
    q ∈ byColor (data L R) c.val (key j) ↔
      ∃ v ∈ (Center.compute R b j).2, Center.colors R b ht j v = c ∧ (key j,v.val) = q := by
  rw [byColor,group_eq L h hd ht]
  simp only [colored,List.filter_map,List.map_map,Function.comp_def,List.mem_map,
    List.mem_filter,mem_sort,decide_eq_true_eq,Fin.val_inj,and_assoc]

theorem mem_labels (q : Label) :
    q ∈ labels (data L R) c.val ↔
      ∃ i : ↥(Center.kept R b ht c), mark i.val = q := by
  have ha (k) : k ∈ Deletion.Metric.active (data L R) ↔ ∃ j ∈ Center.active R b, key j = k := by
    rw [← List.mem_toFinset,Deletion.Metric.active_eq L h hd,mem_image]
  simp only [labels,List.mem_dedup,List.mem_flatMap,ha]
  constructor
  · rintro ⟨k,⟨j,hj,rfl⟩,hh⟩
    obtain ⟨v,hv,hc,rfl⟩ := (mem_byColor L h hd ht c j _).mp hh
    exact ⟨⟨⟨j,v⟩,mem_sigma.mpr ⟨hj,mem_filter.mpr ⟨hv,hc⟩⟩⟩,rfl⟩
  rintro ⟨⟨⟨j,v⟩,hv⟩,rfl⟩
  obtain ⟨hj,hv⟩ := mem_sigma.mp hv
  obtain ⟨hv,hc⟩ := mem_filter.mp hv
  exact ⟨_,⟨j,hj,rfl⟩,(mem_byColor L h hd ht c j _).mpr ⟨v,hv,hc,rfl⟩⟩

theorem label_order :
    ∃ u : Order ↥(Center.kept R b ht c),
      labels (data L R) c.val = u.elems.map (fun i => mark i.val) :=
  order_of_list _ (List.nodup_dedup _) (mark_injective.comp Subtype.val_injective)
    (mem_labels L h hd ht c)

end Spec
end ThinTrees.Runtime.Centers
