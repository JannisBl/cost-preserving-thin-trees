module

public import ThinTrees.RuntimeDeletionMetricTime
public import ThinTrees.RuntimeEntropyLog
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

/-! # High edges and active dyadic scales

Compute the dyadic interval from a bounded scan of the bit length of
each price. Keep its integer exponent and its rational left endpoint.
Only high edges use a bin. This avoids any need to evaluate a logarithm
at nonpositive prices.
-/

namespace ThinTrees.Runtime.Deletion.Metric
open Form Form.Prices RuntimeEntropy Turing.MultiTapeTM ComputableInPolyTime
open LeafLP (Order)

abbrev Key := ℤ × ℚ
abbrev Tag := Bool × Key × ℕ × ℕ
abbrev encKey := encProd encIntBin encRat
abbrev encTag := encProd encBool (encProd encKey LeafLP.encPair)

def identify (q : ℚ) : Key := ((Log.shift q:ℤ) - Log.width q, Log.scale q)

def classify (D : Table) (b : Block) (q : ℚ) : Tag :=
  if read D b.1 b.2.1 < 2*q then (true,identify q,b.1,b.2.1)
  else (false,(0,0),b.1,b.2.1)

def rows (x : Input) : List Tag :=
  (x.2.2.2.zip (prices x)).map fun p => classify (distances x) p.1 p.2

def active (x : Input) : List Key := (((rows x).filter Prod.fst).map fun z => z.2.1).dedup

theorem identify_time : ComputableInPolyTime identify encRat encKey :=
  (intBin_sub' (intBin_natCast_unary.comp Log.shift_time)
    (intBin_natCast_unary.comp Log.width_time)).prod Log.scale_time

theorem classify_time :
    ComputableInPolyTime (fun z : Table × Block × ℚ => classify z.1 z.2.1 z.2.2)
      (encProd encTable (encProd encBlock encRat)) encTag := by
  have h := id' (encIn := encProd encTable (encProd encBlock encRat))
  have u := h.snd'.fst'.fst'
  have v := h.snd'.fst'.snd'.fst'
  have q := h.snd'.snd'
  exact ite_decide (rat_lt' (read_time h.fst' u v) (rat_mul' (const 2) q))
    ((const true).prod ((identify_time.comp q).prod (u.prod v)))
    ((const false).prod ((const (0,0)).prod (u.prod v)))

theorem rows_time : ComputableInPolyTime rows encInput (encList encTag) := by
  have h := id' (encIn := encInput)
  exact mapWith classify_time distances_time ((zip encBlock encRat).comp
    (h.snd'.snd'.snd'.prod prices_time))

theorem active_time : ComputableInPolyTime active encInput (encList encKey) := by
  have h := id' (encIn := encTag)
  have hs := (ComputableInPolyTime.filter h.fst').comp rows_time
  exact ((ComputableInPolyTime.map h.snd'.fst').comp hs).dedup

section Spec
variable {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Prices.Data P} {Q : Blocks P}
  (L : Order P.Edge) (h : Represents R Q b) (hd : Tour.Metric (Prices.d Q))

def key (j : ℤ) : Key := (j,BinScan.power j)

def tag (R : Prices.Data P) (b : ℕ) (e : P.Edge) : Tag :=
  if e ∈ highQ R then (true,key (binsQ R b e),(src P e).val,(dst P e).val)
  else (false,(0,0),(src P e).val,(dst P e).val)

include h hd

theorem identify_eq (e : P.Edge) (he : e ∈ highQ R) :
    identify (priceQ R e) = key (binsQ R b e) := by
  have hp : 0 < priceQ R e := by
    have hh := (Finset.mem_filter.mp he).2
    have hn := hd.nn (src P e) (dst P e)
    rw [← h.distance] at hn
    have hn' : 0 ≤ distQ R (src P e) (dst P e) := by exact_mod_cast hn
    linarith
  have hb := BinScan.scan_spec (h.price_work e).bits hp
  change BinScan.power (binsQ R b e) ≤ priceQ R e ∧
    priceQ R e < 2 * BinScan.power (binsQ R b e) at hb
  rw [← BinScan.power_step] at hb
  have heq (j : ℤ) : BinScan.power j ≤ priceQ R e ↔ j ≤ Int.log 2 (priceQ R e) := by
    simpa only [BinScan.power,Nat.cast_ofNat] using Int.zpow_le_iff_le_log
      (x := j) (by decide : 1 < 2) hp
  have hl := (heq _).mp hb.1
  have hu := mt (heq _).mpr (not_le.mpr hb.2)
  have hi : Int.log 2 (priceQ R e) = binsQ R b e := by omega
  rw [identify,Log.shift_eq hp,Log.scale_eq hp,hi]
  rfl

theorem rows_eq : rows (data L R) = L.elems.map (tag R b) := by
  rw [rows,distances_eq,prices_eq]
  simp only [data,List.zip_map',List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  simp only [classify,read,table,lookup,tag]
  have hh : e ∈ highQ R ↔ distQ R (src P e) (dst P e) < 2 * priceQ R e := by
    simp [highQ]
  by_cases he : e ∈ highQ R
  · simp only [he,hh.mp he,ite_true,identify_eq h hd e he]
  simp only [he,mt hh.mpr he,ite_false]

theorem active_eq :
    (active (data L R)).toFinset = (Center.active R b).image key := by
  rw [active,rows_eq L h hd,List.toFinset_dedup,List.toFinset_map,List.toFinset_filter,
    List.toFinset_map,show L.elems.toFinset = Finset.univ by ext; simp [L.all]]
  ext k
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Center.active]
  constructor
  · rintro ⟨z,⟨⟨e,rfl⟩,ht⟩,rfl⟩
    by_cases he : e ∈ highQ R
    · exact ⟨_,⟨e,he,rfl⟩,by simp [tag,he]⟩
    simp [tag,he] at ht
  rintro ⟨_,⟨e,he,rfl⟩,rfl⟩
  exact ⟨_,⟨⟨e,rfl⟩,by simp [tag,he]⟩,by simp [tag,he]⟩

end Spec
end ThinTrees.Runtime.Deletion.Metric
