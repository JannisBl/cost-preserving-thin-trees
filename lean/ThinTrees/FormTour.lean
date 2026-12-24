module

public import ThinTrees.FormLaminar

@[expose] public section

/-! # The doubled shortest tree and the dyadic residue classes -/

noncomputable section
namespace ThinTrees.Form.Tour
open Finset
open scoped Classical
variable {V E : Type} {d : V → V → ℝ} {u : ℝ}
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

/-- An arc in each direction for each edge of the spanning tree. The
proof of the prefix estimate uses only that the tour exits each cut. -/
def double (d : Vertex n → Vertex n → ℝ) {U : Finset (Fin m)} (ht : U ∈ G.trees) :
    Walk d (U × Bool) where
  src arc := if arc.2 then G.src arc.1 else G.dst arc.1
  dst arc := if arc.2 then G.dst arc.1 else G.src arc.1
  exits s hs := by
    obtain ⟨e,he,hc⟩ := ht.1 s hs
    unfold Graph.Cross at hc
    refine ⟨(⟨e,he⟩,s (G.src e)),?_⟩
    cases hu : s (G.src e) <;> cases hv : s (G.dst e) <;> simp_all

theorem double_length {d : Vertex n → Vertex n → ℝ} (hd : Metric d)
    {U : Finset (Fin m)} (ht : U ∈ G.trees) :
    ∑ e, edge (double d ht) e = 2 * ∑ e ∈ U, d (G.src e) (G.dst e) := by
  rw [Fintype.sum_prod_type,← sum_coe_sort U,Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [edge,double,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
  rw [hd.symm (G.dst e) (G.src e),two_mul]

theorem shortest (T : Pack G x t) (ht : 0 < t) (d : Vertex n → Vertex n → ℝ) :
    ∃ i : Fin t, ∑ e ∈ (T i).val, d (G.src e) (G.dst e) ≤ length T d / t := by
  let L := fun i => ∑ e ∈ (T i).val, d (G.src e) (G.dst e)
  obtain ⟨i,_,hi⟩ := exists_min_image univ L ⟨⟨0,ht⟩,mem_univ _⟩
  have he : ∑ i, L i = length T d := by
    unfold length Pack.usage
    simp only [Nat.cast_sum,Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp [L,mark,ite_mul]
  refine ⟨i,(le_div_iff₀' (by positivity : 0 < (t:ℝ))).mpr ?_⟩
  simpa [he,L] using (sum_le_sum (s := univ) fun j hj => hi j hj).trans_eq he

def separation (u : ℝ) := 1 / (64 * u)

theorem sep_pos (hu : 1 ≤ u) : 0 < separation u := by
  have hu' : 0 < u := by linarith
  unfold separation
  positivity

theorem sep_le (hu : 1 ≤ u) : separation u ≤ 1 := by
  unfold separation
  rw [div_le_iff₀ (by linarith : 0 < 64*u)]
  linarith

/-- Choose a spacing between scales guaranteeing that the diameter of a
smaller cluster is at most the small radius in the next larger scale. -/
theorem spacing (hu : 1 ≤ u) : ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ 62 * Real.log (2*u) ∧
    10^7 ≤ separation u * (2:ℝ)^m := by
  let m := ⌈60 * Real.log (2*u)⌉₊
  have hu' : 0 < u := by linarith
  have h2 : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl : 1/2 ≤ Real.log (2*u) :=
    h2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hm : 60 * Real.log (2*u) ≤ m := Nat.le_ceil _
  have hpos : 0 < (m:ℝ) := by linarith
  refine ⟨m,by exact_mod_cast hpos,?_,?_⟩
  · unfold m
    linarith only [hl,Nat.ceil_lt_add_one (by linarith : 0 ≤ 60 * Real.log (2*u))]
  have hpow : (2*u)^30 ≤ (2:ℝ)^m := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    linarith only [hm,mul_le_mul_of_nonneg_left h2 hpos.le]
  have hu30 : u ≤ u^30 := le_self_pow₀ hu (by decide)
  rw [separation,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [mul_pow] at hpow
  linarith only [hu',hu30,hpow]

def residue {m : ℕ} (hm : 0 < m) (k : ℤ) : Fin m :=
  ⟨(k % m).toNat,by have := Int.emod_lt_of_pos k (by exact_mod_cast hm : 0 < (m:ℤ)); omega⟩

theorem residue_gap {m : ℕ} (hm : 0 < m) (hs : 10^7 ≤ separation u * (2:ℝ)^m)
    (hu : 1 ≤ u) {k l : ℤ} (he : residue hm k = residue hm l) (hlt : (2:ℝ)^k < 2^l) :
    10^7 * (2:ℝ)^k ≤ separation u * 2^l := by
  have hkl := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp hlt
  have hmod : k ≡ l [ZMOD (m:ℤ)] := by
    have hh := congrArg Fin.val he
    simp only [residue] at hh
    change k % m = l % m
    have hk := Int.emod_nonneg k (by omega : (m:ℤ) ≠ 0)
    have hl := Int.emod_nonneg l (by omega : (m:ℤ) ≠ 0)
    omega
  have hle := Int.le_of_dvd (by omega : 0 < l - k) hmod.dvd
  calc
    _ ≤ (separation u * (2:ℝ)^m) * 2^k := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = separation u * 2^((m:ℤ)+k) := by rw [zpow_add₀ (by norm_num),zpow_natCast,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (sep_pos hu).le

structure Dyadic (d : V → V → ℝ) (u : ℝ) (S : Finset (Cluster V)) : Prop where
  good : ∀ b ∈ S, Good d (separation u) b
  sep : ∀ b ∈ S, ∀ c ∈ S, b.r = c.r → b ≠ c →
    ∀ x ∈ b.points, ∀ y ∈ c.points, separation u * b.r < d x y
  power : ∀ b ∈ S, ∃ k : ℤ, b.r = 2^k

theorem Dyadic.tour [Fintype E] {S : Finset (Cluster V)}
    (h : Dyadic d u S) (hu : 1 ≤ u) (hd : Metric d) (W : Walk d E) :
    ∑ b ∈ S, mass (separation u) b ≤ 62 * Real.log (2*u) * (∑ e, edge W e) := by
  obtain ⟨m,hm,hk,hs⟩ := spacing hu
  choose! k hpow using h.power
  let f := fun b => residue hm (k b)
  have hc (i : Fin m) : Family d (separation u) (S.filter fun b => f b = i) := by
    refine ⟨hd,sep_pos hu,sep_le hu,fun b hb => h.good b (mem_filter.mp hb).1,
      fun b hb c hc => h.sep b (mem_filter.mp hb).1 c (mem_filter.mp hc).1,?_⟩
    intro b hb c hc hlt
    obtain ⟨hb,hi⟩ := mem_filter.mp hb
    obtain ⟨hc,hj⟩ := mem_filter.mp hc
    rw [hpow b hb,hpow c hc] at hlt ⊢
    exact residue_gap hm hs hu (hi.trans hj.symm) hlt
  have hh := sum_le_sum (s := univ) fun i _ => (hc i).total W
  rw [sum_fiberwise,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => hd.nn _ _))

theorem Dyadic.removed {d : Vertex n → Vertex n → ℝ} {S : Finset (Cluster (Vertex n))}
    (h : Dyadic d u S) (hu : 1 ≤ u) (hd : Metric d) (T : Pack G x t) (ht : 0 < t) :
    ∑ b ∈ S, (b.points.card : ℝ) * b.r ≤ 640000000 * u * Real.log (2*u) * length T d / t := by
  obtain ⟨i,hi⟩ := shortest T ht d
  have hh := h.tour hu hd (double d (T i).property.1)
  rw [double_length hd] at hh
  have hu' : 0 < u := by linarith
  have hlog : 0 ≤ Real.log (2*u) := Real.log_nonneg (by linarith)
  have hd' := length_nn T hd.nn
  calc
    _ = 1280*u * (∑ b ∈ S, mass (separation u) b) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold mass radius separation
      field_simp
      ring
    _ ≤ 1280*u * (62 * Real.log (2*u) * (2 * (length T d / t))) := by
      refine mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity)
      gcongr
    _ = 158720 * u * Real.log (2*u) * length T d / t := by ring
    _ ≤ _ := by gcongr; norm_num

end ThinTrees.Form.Tour
