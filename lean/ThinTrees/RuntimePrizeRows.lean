module

public import ThinTrees.RuntimePrizeIncrement

@[expose] public section

/-! # Active geometric rows for odd-coordinate rounding

For the dyadic accuracy at level j, the reciprocal is the integer
32(j+1)². This gives a unary polynomial-time computation of the last
candidate exponent. The weights and geometric values stay in binary.
The tables retain original edge indices so that the transition to
the active subtype is one-to-one.
-/

namespace ThinTrees.Runtime.PrizeRows
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm Finset DenseLP.Binary

abbrev Input := List Bool × List ℚ × ℕ
abbrev encInput := encProd encBits (encProd encVec encUnary)
abbrev Row := ℕ × ℕ
abbrev encRow := encProd encUnary encUnary

def factor (j : ℕ) := 32 * (j+1)^2

lemma inv_accuracy (j : ℕ) : (accuracy (1/2) j)⁻¹ = (factor j : ℚ) := by
  unfold accuracy factor
  rw [inv_div]
  push_cast
  ring

lemma last_eq (j : ℕ) :
    Presentation.last (accuracy (1/2) j) =
      (4000 * (factor j)^4) * Nat.clog 2 (8 * (factor j)^2) := by
  have h₁ (ε : ℚ) : 1 / (ε^2 / Presentation.scale ε / 1000) = 4000 * (ε⁻¹)^4 := by
    simp only [Presentation.scale,div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
    norm_num
    ring
  have h₂ (ε : ℚ) : 2 * Presentation.scale ε = 8 * (ε⁻¹)^2 := by
    simp only [Presentation.scale,div_eq_mul_inv,inv_pow]
    ring
  rw [Presentation.last,h₁,h₂,inv_accuracy]
  norm_cast

theorem factor_time : ComputableInPolyTime factor encUnary encUnary :=
  unary_mul' (const 32) ((unary_pow 2).comp unary_succ)

theorem last_time :
    ComputableInPolyTime (fun j => Presentation.last (accuracy (1/2) j)) encUnary encUnary := by
  simp only [last_eq]
  exact unary_mul' (unary_mul' (const 4000) ((unary_pow 4).comp factor_time))
    ((unary_clog_const 2).comp (unary_mul' (const 8) ((unary_pow 2).comp factor_time)))

theorem scale_time : ComputableInPolyTime Presentation.scale encRat encRat :=
  rat_div' (const 4) (rat_pow' id' (const 2))

theorem ratio_time : ComputableInPolyTime Presentation.ratio encRat encRat :=
  rat_add' (const 1) (rat_div' (rat_div' (rat_pow' id' (const 2)) scale_time) (const 1000))

def weights (p : List Bool × List ℚ) :=
  p.2.map fun v => v / (Blocks.filterVec p.1 p.2).sum

def weight (x : Input) (i : ℕ) :=
  (weights (x.1,x.2.1)).getD i 0

def q (x : Input) (a : Row) := Presentation.q (weight x) (accuracy (1/2) x.2.2) a

def keep (x : Input) (a : Row) :=
  decide (a.2 = 0 ∨ q x (a.1,a.2-1) < 2 * weight x a.1)

def candidates (x : Input) :=
  (Augmentation.edges x.1) ×ˢ (List.range (Presentation.last (accuracy (1/2) x.2.2)+1))

def rows (x : Input) := (candidates x).filter (keep x)

theorem weights_time : ComputableInPolyTime weights (encProd encBits encVec) encVec := by
  have hp := snd encBits encVec
  have ht := rat_sum.comp (Blocks.filter_time (fst encBits encVec) hp)
  unfold weights
  apply mapWithInput hp
  exact rat_div' (snd _ encRat) (ht.comp (fst _ encRat))

theorem weight_time :
    ComputableInPolyTime (fun p => weight p.1 p.2) (encProd encInput encUnary) encRat := by
  have hx := fst encInput encUnary
  have hw := weights_time.comp (hx.fst'.prod hx.snd'.fst')
  exact listGetDWithInput hw (snd encInput encUnary) 0

theorem q_time : ComputableInPolyTime (fun p => q p.1 p.2) (encProd encInput encRow) encRat := by
  have hx := fst encInput encRow
  have ha := snd encInput encRow
  have he := PrizeIncrement.accuracy_time.comp hx.snd'.snd'
  have hw := weight_time.comp (hx.prod ha.fst')
  exact rat_mul' (rat_div' hw (scale_time.comp he)) (rat_pow' (ratio_time.comp he) ha.snd')

theorem keep_time :
    ComputableInPolyTime (fun p => keep p.1 p.2) (encProd encInput encRow) encBool := by
  have hx := fst encInput encRow
  have ha := snd encInput encRow
  have hw := weight_time.comp (hx.prod ha.fst')
  have hq := q_time.comp (hx.prod (ha.fst'.prod (unary_sub' ha.snd' (const 1))))
  exact ComputableInPolyTime.decide_or (ha.snd'.decide_eq' (const 0))
    (rat_lt' hq (rat_mul' (const 2) hw))

theorem candidates_time : ComputableInPolyTime candidates encInput (encList encRow) := by
  have hx := id' (encIn := encInput)
  have hi := Augmentation.edges_time.comp hx.fst'
  have hj := unary_range' (unary_succ.comp (last_time.comp hx.snd'.snd'))
  change ComputableInPolyTime (fun x : Input => (Augmentation.edges x.1).flatMap fun i =>
    (List.range (Presentation.last (accuracy (1/2) x.2.2)+1)).map (fun j => (i,j))) _ _
  apply flatMapWithInput hi
  apply mapWithInput (hj.comp (fst encInput encUnary))
  exact (fst _ encUnary).snd'.prod (snd _ encUnary)

theorem rows_time : ComputableInPolyTime rows encInput (encList encRow) :=
  filterWithInput (test := keep) candidates_time keep_time

theorem rows_nodup (x : Input) : (rows x).Nodup :=
  List.Nodup.filter _ ((List.Nodup.filter _ List.nodup_range).product List.nodup_range)

variable {m : ℕ} (O : Label m) (p : QVector m) (j : ℕ)

def normalized (e : ↥O) := p e.val / ∑ i ∈ O, p i

lemma weights_eq :
    weights (maskOf O,List.ofFn p) = List.ofFn (fun e => p e / ∑ i ∈ O, p i) := by
  simp only [weights,Blocks.filter_eq,List.sum_ofFn,CostLP.restrict,List.map_ofFn,Function.comp_def]
  rw [← Finset.sum_filter]
  simp

lemma weight_eq (e : ↥O) :
    weight (maskOf O,List.ofFn p,j) e.val.val = normalized O p e := by
  rw [weight,weights_eq,lookup]
  rfl

lemma q_val (e : ↥O) (i : ℕ) :
    q (maskOf O,List.ofFn p,j) (e.val.val,i) =
      Presentation.q (normalized O p) (accuracy (1/2) j) (e,i) := by
  simp only [q,Presentation.q,weight_eq]

abbrev Table := ↥(Presentation.rows (normalized O p) (accuracy (1/2) j))

def row {O : Label m} {p : QVector m} {j : ℕ} (a : Table O p j) : Row :=
  (a.val.1.val.val,a.val.2)

lemma row_injective : Function.Injective (row (O := O) (p := p) (j := j)) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext (Subtype.ext (Fin.ext h₁)) h₂)

theorem q_eq (a : Table O p j) :
    q (maskOf O,List.ofFn p,j) (row a) =
      Presentation.q (normalized O p) (accuracy (1/2) j) a.val :=
  q_val O p j a.val.1 a.val.2

theorem mem_rows (t : Row) :
    t ∈ rows (maskOf O,List.ofFn p,j) ↔ ∃ a : Table O p j, row a = t := by
  rcases t with ⟨i,r⟩
  simp only [rows,candidates,Augmentation.edges_mask,List.mem_filter,List.mem_product,
    List.mem_map,Finset.mem_sort,List.mem_range,keep,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨e,he,rfl⟩,hr⟩,h⟩
    let a : ↥O := ⟨e,he⟩
    refine ⟨⟨(a,r),?_⟩,rfl⟩
    simp only [Presentation.rows,mem_filter,mem_product,mem_univ,true_and,mem_range,hr]
    rw [← q_val,← weight_eq]
    exact h
  rintro ⟨a,ha⟩
  simp only [row,Prod.mk.injEq] at ha
  rcases ha with ⟨rfl,rfl⟩
  have h := a.property
  simp only [Presentation.rows,mem_filter,mem_product,mem_univ,true_and,mem_range] at h
  exact ⟨⟨⟨_,a.val.1.property,rfl⟩,h.1⟩,by rw [q_val,weight_eq]; exact h.2⟩

def active (x : List Bool × List ℚ) :=
  (Augmentation.edges x.1).map fun i => (weights x).getD i 0

theorem active_time : ComputableInPolyTime active (encProd encBits encVec) encVec := by
  unfold active
  apply mapWithInput (Augmentation.edges_time.comp (fst encBits encVec))
  exact listGetDWithInput (weights_time.comp (fst _ encUnary)) (snd _ encUnary) 0

def labelOrder : Fin O.card ≃ ↥O := (O.orderIsoOfFin rfl).toEquiv

lemma active_eq :
    active (maskOf O,List.ofFn p) = List.ofFn (fun i => normalized O p (labelOrder O i)) := by
  rw [active,Augmentation.edges_mask,← Finset.listMap_orderEmbOfFin_finRange O rfl,
    List.map_map,← List.ofFn_eq_map]
  simp only [List.map_ofFn,Function.comp_def,weights_eq,lookup]
  rfl

end ThinTrees.Runtime.PrizeRows
