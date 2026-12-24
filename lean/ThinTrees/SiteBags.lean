module

public import ThinTrees.Site

@[expose] public section

/-! # The children of a node of the laminar family

Each site is a nonempty set of original vertices. Under a restriction
we retain the appropriate children. Contraction replaces them by their
union. Summing any statistic of the children minus the same statistic
of the parent is therefore invariant under refinement.
-/

noncomputable section
namespace ThinTrees.Site
open Finset

structure Bags (n d : ℕ) where
  bag : Fin d → Finset (Fin (n+1))
  nonempty : ∀ i, (bag i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (bag i) (bag j)

variable {n m d k : ℕ} {Y : Finset (Fin d)}

def bags (P : Site n m) : Bags n (P.rank+1) := ⟨P.bag,P.nonempty,P.disjoint⟩

namespace Bags

variable (B : Bags n d)

def full := univ.biUnion B.bag

def balance (f : Finset (Fin (n+1)) → ℝ) := (∑ i, f (B.bag i)) - f B.full

def merge (S : Finset (Fin d)) (p : Fin d → Fin k)
    (hp : ∀ i, ∃ v ∈ S, p v = i) : Bags n k where
  bag i := (S.filter fun v ↦ p v = i).biUnion B.bag
  nonempty := by
    intro i
    obtain ⟨v,hv,he⟩ := hp i
    obtain ⟨a,ha⟩ := B.nonempty v
    exact ⟨a,mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,he⟩,ha⟩⟩
  disjoint := by
    intro i j hn
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨v,hv,ha⟩ := mem_biUnion.mp ha
    obtain ⟨u,hu,hb⟩ := mem_biUnion.mp hb
    have hne : v ≠ u := by
      intro he
      subst u
      exact hn ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2)
    exact disjoint_left.mp (B.disjoint _ _ hne) ha hb

lemma merge_full (S : Finset (Fin d)) (p : Fin d → Fin k) (hp) :
    (B.merge S p hp).full = S.biUnion B.bag := by
  ext a
  simp [full,merge]

lemma merge_mem {S : Finset (Fin d)} {p : Fin d → Fin k} {hp}
    {a v} (hv : v ∈ S) (ha : a ∈ B.bag v) : a ∈ (B.merge S p hp).bag (p v) :=
  mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,rfl⟩,ha⟩

variable (D : Decomposition.Split Y)

def left : Bags n Y.card := B.merge Y D.left D.left_onto

def right : Bags n (Yᶜ.card+1) :=
  B.merge univ D.right fun i ↦ by
    obtain ⟨v,hv⟩ := D.right_onto i
    exact ⟨v,mem_univ _,hv⟩

lemma left_mem {a v} (hv : v ∈ Y) (ha : a ∈ B.bag v) :
    a ∈ (B.left D).bag (D.left v) := B.merge_mem hv ha

lemma right_mem {a v} (ha : a ∈ B.bag v) :
    a ∈ (B.right D).bag (D.right v) := B.merge_mem (mem_univ _) ha

lemma left_apply (v : Fin d) (hv : v ∈ Y) : (B.left D).bag (D.left v) = B.bag v := by
  ext a
  refine ⟨fun ha ↦ ?_,fun ha ↦ B.left_mem D hv ha⟩
  obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  exact (D.left_inj hu hv he : u = v) ▸ ha

lemma right_apply (v : Fin d) (hv : v ∈ Yᶜ) : (B.right D).bag (D.right v) = B.bag v := by
  ext a
  refine ⟨fun ha ↦ ?_,fun ha ↦ B.right_mem D ha⟩
  obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
  have he := (mem_filter.mp hu).2
  have hu' : u ∈ Yᶜ := mem_compl.mpr fun h ↦ mem_compl.mp hv
    ((D.right_zero v).mp (he.symm.trans ((D.right_zero u).mpr h)))
  exact (D.right_inj hu' hv he : u = v) ▸ ha

lemma split_balance (f : Finset (Fin (n+1)) → ℝ) :
    (B.left D).balance f + (B.right D).balance f = B.balance f := by
  have hl : ∑ v ∈ Y, f (B.bag v) = ∑ i, f ((B.left D).bag i) := by
    refine sum_bij' (fun v _ ↦ D.left v) (fun i _ ↦ (D.left_onto i).choose)
      (fun _ _ ↦ mem_univ _) (fun i _ ↦ (D.left_onto i).choose_spec.1) ?_
      (fun i _ ↦ (D.left_onto i).choose_spec.2) (fun v hv ↦ by rw [B.left_apply D v hv])
    intro v hv
    exact D.left_inj (D.left_onto _).choose_spec.1 hv (D.left_onto _).choose_spec.2
  have hr : ∑ v ∈ Yᶜ, f (B.bag v) = ∑ i ∈ univ.erase 0, f ((B.right D).bag i) := by
    refine sum_bij (fun v _ ↦ D.right v) ?_ (fun _ ha _ hb he ↦ D.right_inj ha hb he) ?_
      (fun v hv ↦ by rw [B.right_apply D v hv])
    · intro v hv
      exact mem_erase.mpr ⟨fun h ↦ mem_compl.mp hv ((D.right_zero v).mp h),mem_univ _⟩
    intro i hi
    obtain ⟨v,rfl⟩ := D.right_onto i
    exact ⟨v,mem_compl.mpr fun h ↦ (mem_erase.mp hi).1 ((D.right_zero _).mpr h),rfl⟩
  have he : (B.right D).bag 0 = (B.left D).full := by
    rw [left,merge_full]
    simp [right,merge,D.right_zero]
  have hf : (B.right D).full = B.full := B.merge_full _ _ _
  unfold balance
  rw [← hl, hf, ← sum_erase_add _ _ (mem_univ (0 : Fin (Yᶜ.card+1))), ← hr, he]
  linarith [sum_add_sum_compl Y (fun i ↦ f (B.bag i))]

end Bags
end ThinTrees.Site
