module

public import ThinTrees.RuntimePresentation

@[expose] public section

/-! # Geometric rows at an arbitrary positive accuracy

Compute the two ceilings in binary. A supplied unary upper bound on
the reciprocal accuracy permits their use as iteration counts. The
bounds are applied even on malformed inputs. -/

namespace ThinTrees.Runtime.ExecGrid
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PrizeAlgorithm Finset DenseLP.Binary
open PrizeRows (weights weights_time weights_eq normalized scale_time ratio_time Row encRow)
open Halving (Grid encGrid)
open RuntimeThreshold (ceil_time)

abbrev encRange := encProd encRat encUnary
abbrev Input := List Bool × List ℚ × ℚ × ℕ
abbrev encInput := encProd encBits (encProd encVec encRange)

def last (a : ℚ × ℕ) :=
  min (4000*a.2^4) ⌈1/(a.1^2/Presentation.scale a.1/1000)⌉₊ *
    Nat.clog 2 (min (8*a.2^2) ⌈2*Presentation.scale a.1⌉₊)

theorem last_time : ComputableInPolyTime last encRange encUnary := by
  have he := fst encRat encUnary
  have hn := snd encRat encUnary
  have hs := scale_time.comp he
  have hx := rat_div' (rat_div' (rat_pow' he (const 2)) hs) (const 1000)
  exact unary_mul' (binary_min_unary' (unary_mul' (const 4000) ((unary_pow 4).comp hn))
    (ceil_time.comp (rat_div' (const 1) hx)))
    ((unary_clog_const 2).comp (binary_min_unary'
      (unary_mul' (const 8) ((unary_pow 2).comp hn)) (ceil_time.comp (rat_mul' (const 2) hs))))

theorem last_eq (ε : ℚ) (n : ℕ) (he : 0 < ε) (hn : ε⁻¹ ≤ (n:ℚ)) :
    last (ε,n) = Presentation.last ε := by
  have h₁ (ε : ℚ) : 1 / (ε^2 / Presentation.scale ε / 1000) = 4000 * (ε⁻¹)^4 := by
    simp only [Presentation.scale,div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
    norm_num
    ring
  have h₂ (ε : ℚ) : 2 * Presentation.scale ε = 8 * (ε⁻¹)^2 := by
    simp only [Presentation.scale,div_eq_mul_inv,inv_pow]
    ring
  rw [last,Presentation.last,h₁,h₂]
  congr 1
  · apply min_eq_right
    apply Nat.ceil_le.mpr
    push_cast
    gcongr
  congr 1
  apply min_eq_right
  apply Nat.ceil_le.mpr
  push_cast
  gcongr

def weight (x : Input) (i : ℕ) :=
  (weights (x.1,x.2.1)).getD i 0

def q (x : Input) (a : Row) := Presentation.q (weight x) x.2.2.1 a

def keep (x : Input) (a : Row) :=
  decide (a.2 = 0 ∨ q x (a.1,a.2-1) < 2 * weight x a.1)

def candidates (x : Input) :=
  (Augmentation.edges x.1) ×ˢ (List.range (last x.2.2+1))

def rows (x : Input) := (candidates x).filter (keep x)

theorem weight_time :
    ComputableInPolyTime (fun p => weight p.1 p.2) (encProd encInput encUnary) encRat := by
  have hx := fst encInput encUnary
  have hw := weights_time.comp (hx.fst'.prod hx.snd'.fst')
  exact listGetDWithInput hw (snd encInput encUnary) 0

theorem q_time : ComputableInPolyTime (fun p => q p.1 p.2) (encProd encInput encRow) encRat := by
  have hx := fst encInput encRow
  have ha := snd encInput encRow
  have he := hx.snd'.snd'.fst'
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
    (List.range (last x.2.2+1)).map (fun j => (i,j))) _ _
  apply flatMapWithInput hi
  apply mapWithInput (hj.comp (fst encInput encUnary))
  exact (fst _ encUnary).snd'.prod (snd _ encUnary)

theorem rows_time : ComputableInPolyTime rows encInput (encList encRow) :=
  filterWithInput (test := keep) candidates_time keep_time

theorem rows_nodup (x : Input) : (rows x).Nodup :=
  List.Nodup.filter _ ((List.Nodup.filter _ List.nodup_range).product List.nodup_range)

def grid (x : Input) : Grid :=
  (rows x).map fun i => (i,q x i)

theorem grid_time : ComputableInPolyTime grid encInput encGrid :=
  mapWithInput (f := fun x i => (i,q x i)) rows_time
    ((snd _ encRow).prod q_time)

variable {m : ℕ} (O : Label m) (p : QVector m) (ε : ℚ) (n : ℕ)

lemma weight_eq (e : ↥O) :
    weight (maskOf O,List.ofFn p,ε,n) e.val.val = normalized O p e := by
  rw [weight,weights_eq,lookup]
  rfl

lemma q_val (e : ↥O) (i : ℕ) :
    q (maskOf O,List.ofFn p,ε,n) (e.val.val,i) =
      Presentation.q (normalized O p) ε (e,i) := by
  simp only [q,Presentation.q,weight_eq]

abbrev Table := ↥(Presentation.rows (normalized O p) ε)

def row {O : Label m} {p : QVector m} {ε : ℚ} (a : Table O p ε) : Row :=
  (a.val.1.val.val,a.val.2)

lemma row_injective : Function.Injective (row (O := O) (p := p) (ε := ε)) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext (Subtype.ext (Fin.ext h₁)) h₂)

theorem q_eq (a : Table O p ε) :
    q (maskOf O,List.ofFn p,ε,n) (row a) =
      Presentation.q (normalized O p) ε a.val :=
  q_val O p ε n a.val.1 a.val.2

variable (he : 0 < ε) (hn : ε⁻¹ ≤ (n:ℚ))

include he hn

theorem mem_rows (t : Row) :
    t ∈ rows (maskOf O,List.ofFn p,ε,n) ↔ ∃ a : Table O p ε, row a = t := by
  rcases t with ⟨i,r⟩
  simp only [rows,candidates,last_eq ε n he hn,Augmentation.edges_mask,List.mem_filter,List.mem_product,
    List.mem_map,Finset.mem_sort,List.mem_range,keep,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨e,he,rfl⟩,hr⟩,h⟩
    let a : ↥O := ⟨e,he⟩
    refine ⟨⟨(a,r),?_⟩,rfl⟩
    simp only [Presentation.rows,mem_filter,mem_product,mem_univ,true_and,mem_range,hr]
    rw [← q_val O p ε n,← weight_eq O p ε n]
    exact h
  rintro ⟨a,ha⟩
  simp only [row,Prod.mk.injEq] at ha
  rcases ha with ⟨rfl,rfl⟩
  have h := a.property
  simp only [Presentation.rows,mem_filter,mem_product,mem_univ,true_and,mem_range] at h
  exact ⟨⟨⟨_,a.val.1.property,rfl⟩,h.1⟩,by rw [q_val,weight_eq]; exact h.2⟩

theorem grid_entries (r : Row) (q : ℚ) :
    (r,q) ∈ grid (maskOf O,List.ofFn p,ε,n) ↔
      ∃ a : Table O p ε, row a = r ∧
        Presentation.q (normalized O p) ε a.val = q := by
  rw [grid,List.mem_map]
  constructor
  · rintro ⟨v,hv,hpair⟩
    obtain ⟨a,rfl⟩ := (mem_rows O p ε n he hn v).mp hv
    rw [q_eq] at hpair
    exact ⟨a,Prod.mk.inj hpair⟩
  rintro ⟨a,rfl,rfl⟩
  exact ⟨_,(mem_rows O p ε n he hn _).mpr ⟨a,rfl⟩,by rw [q_eq]⟩

theorem rows_length :
    (grid (maskOf O,List.ofFn p,ε,n)).length = Fintype.card (Table O p ε) := by
  let x := (maskOf O,List.ofFn p,ε,n)
  have he : (rows x).toFinset = Finset.univ.image
      (row (O := O) (p := p) (ε := ε)) := by
    ext t
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    exact mem_rows O p ε n he hn t
  rw [grid,List.length_map,← List.toFinset_card_of_nodup (rows_nodup x),he,
    Finset.card_image_of_injective _ (row_injective O p ε),Finset.card_univ]

omit he hn in
theorem nodup (x : Input) : ((grid x).map Prod.fst).Nodup := by
  simpa [grid,List.map_map,Function.comp_def] using rows_nodup x

end ThinTrees.Runtime.ExecGrid
