module

public import ThinTrees.RuntimeDeletionData

@[expose] public section

/-! # Machine bounds for all the demand LP entries -/

namespace ThinTrees.Runtime.Deletion
open Turing.MultiTapeTM ComputableInPolyTime
open LeafLP (product_time encPair)

variable {X : Type} {enc : X ↪ List Bool} {x : X → Input} {D : X → List ℕ}

theorem removed_time {i : X → ℕ} (hd : ComputableInPolyTime D enc encIds)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => removed (D a) (i a)) enc encBool :=
  decide_ne (countWithInput hd hi) (const 0)

theorem live_time {p : X → ℕ × ℕ} (hd : ComputableInPolyTime D enc encIds)
    (hp : ComputableInPolyTime p enc encPair) :
    ComputableInPolyTime (fun a => live (D a) (p a)) enc encBool :=
  bool_not.comp (bool_or' (removed_time hd hp.fst') (removed_time hd hp.snd'))

theorem switch_time {e : X → ℕ} (hx : ComputableInPolyTime x enc encInput)
    (hd : ComputableInPolyTime D enc encIds) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => switch (x a) (D a) (e a)) enc encUnary := by
  have ht := listGetDWithInput hx.snd'.snd'.snd'.fst' he 0
  have hp := listGetDWithInput hx.snd'.snd'.fst' he (0,0)
  exact (removed_time hd ht).ite ((removed_time hd hp.fst').ite hp.snd' hp.fst') ht

theorem dist_time {i j : X → ℕ} (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => dist (i a) (j a)) enc encCode :=
  (const 0).prod (hi.prod hj)

theorem link_time : ComputableInPolyTime link encUnary encCode :=
  (const 1).prod (id'.prod (const 0))

theorem penalty_time : ComputableInPolyTime penalty encUnary encCode :=
  (const 2).prod (id'.prod (const 0))

theorem columns_time {r e : X → ℕ} (hr : ComputableInPolyTime r enc encUnary)
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => columns (r a) (e a)) enc encCodes := by
  have hv := range.comp hr
  exact listAppend' ((dist_time (fst _ _) (snd _ _)).map.comp (product_time hv hv))
    (listAppend' (link_time.map.comp (range.comp he)) (penalty_time.map.comp hv))

theorem prices_time (hx : ComputableInPolyTime x enc encInput)
    (hd : ComputableInPolyTime D enc encIds) :
    ComputableInPolyTime (fun a => prices (x a) (D a)) enc DenseLP.Binary.encVec := by
  have hv := range.comp hx.fst'
  have ht := rat_natCast.comp (unary_to_binary.comp hx.snd'.fst')
  have h0 := (ComputableInPolyTime.map (const (encIn := encPair) (encOut := encRat) 0)).comp
    (product_time hv hv)
  have hp := live_time (fst encIds encPair) (snd encIds encPair)
  have hh := removed_time (hd.comp (fst enc encUnary)) (snd enc encUnary)
  exact listAppend' h0 (listAppend' (mapWith (hp.ite (const 1) (const 0)) hd hx.snd'.snd'.fst')
    (mapWith (hh.ite (const 0) (ht.comp (fst enc encUnary))) id' hv))

theorem diagonal_time : ComputableInPolyTime diagonal encUnary encSparse :=
  (cons' (dist_time id' id') (const [])).prod (const ([],true,false))

theorem symmetry_time : ComputableInPolyTime symmetry encPair encSparse := by
  have hi := fst encUnary encUnary
  have hj := snd encUnary encUnary
  exact (cons' (dist_time hi hj) (const [])).prod
    ((cons' (dist_time hj hi) (const [])).prod (const (true,false)))

theorem triangle_time : ComputableInPolyTime triangle encCode encSparse := by
  have hi := fst encUnary encPair
  have hj := (snd encUnary encPair).fst'
  have hk := (snd encUnary encPair).snd'
  exact (cons' (dist_time hi hk) (const [])).prod
    ((cons' (dist_time hi hj) (cons' (dist_time hj hk) (const []))).prod (const (false,false)))

theorem zero_time : ComputableInPolyTime (fun p : List ℕ × ℕ => zero p.1 p.2)
    (encProd encIds encUnary) encSparse := by
  have hi := penalty_time.comp (snd encIds encUnary)
  exact ite_decide ((fst encIds encUnary).length_list'.decide_ne (const 0))
    ((cons' hi (const [])).prod (const ([],true,false))) (const emptyRow)

theorem connection_time : ComputableInPolyTime (fun p : (Input × List ℕ) × ℕ =>
    connection p.1.1 p.1.2 p.2) (encProd (encProd encInput encIds) encUnary) encSparse := by
  have hx := (fst (encProd encInput encIds) encUnary).fst'
  have hd := (fst (encProd encInput encIds) encUnary).snd'
  have he := snd (encProd encInput encIds) encUnary
  have hp := listGetDWithInput hx.snd'.snd'.fst' he (0,0)
  have hl := link_time.comp he
  have hdij := dist_time hp.fst' hp.snd'
  have hpens := cons' (penalty_time.comp hp.fst') (cons' (penalty_time.comp hp.snd') (const []))
  exact (live_time hd hp).ite ((cons' hdij (cons' hdij (const []))).prod
    ((cons' hl (cons' hl hpens)).prod (const (false,false)))) (const emptyRow)

theorem normalization_time (hx : ComputableInPolyTime x enc encInput)
    (hd : ComputableInPolyTime D enc encIds) :
    ComputableInPolyTime (fun a => normalization (x a) (D a)) enc encSparse := by
  have hp := fst enc encPair
  have he := snd enc encPair
  have hi := switch_time (hx.comp hp) (hd.comp hp) he.fst'
  have hj := switch_time (hx.comp hp) (hd.comp hp) he.snd'
  exact (mapWith (dist_time hi hj) id' hx.snd'.snd'.snd'.snd').prod
    (const ([],true,true))

theorem rows_time (hx : ComputableInPolyTime x enc encInput)
    (hd : ComputableInPolyTime D enc encIds) :
    ComputableInPolyTime (fun a => rows (x a) (D a)) enc (encList encSparse) := by
  have hv := range.comp hx.fst'
  have hp := product_time hv hv
  have he := range.comp hx.snd'.snd'.fst'.length_list'
  dsimp only [rows]
  apply listAppend'
  · exact diagonal_time.map.comp hv
  apply listAppend'
  · exact symmetry_time.map.comp hp
  apply listAppend'
  · exact triangle_time.map.comp (product_time hv hp)
  apply listAppend'
  · exact mapWith zero_time hd hv
  apply listAppend'
  · simpa only [Function.comp_def] using mapWith connection_time (hx.prod hd) he
  exact cons' (normalization_time hx hd) (const [])

abbrev encOriented := encProd encSparse encBool

theorem nonnegative_time : ComputableInPolyTime nonnegative encCode encSparse :=
  (const []).prod ((cons' id' (const [])).prod (const (false,false)))

theorem signed_time : ComputableInPolyTime signed encOriented encRat :=
  (bool_and' (snd encSparse encBool) (fst encSparse encBool).snd'.snd'.fst').ite
    (const (-1)) (const 1)

theorem entry_time : ComputableInPolyTime (fun p : (Sparse × Bool) × Code => entry p.1 p.2)
    (encProd encOriented encCode) encRat := by
  have h := fst encOriented encCode
  have j := snd encOriented encCode
  have hq := rat_natCast.comp unary_to_binary
  exact rat_mul' (signed_time.comp h)
    (rat_sub' (hq.comp (countWithInput h.fst'.fst' j))
      (hq.comp (countWithInput h.fst'.snd'.fst' j)))

theorem rhs_time : ComputableInPolyTime rhs encOriented encRat :=
  rat_mul' signed_time ((fst encSparse encBool).snd'.snd'.snd'.ite (const 1) (const 0))

set_option maxHeartbeats 600000 in
theorem program_time (hx : ComputableInPolyTime x enc encInput)
    (hd : ComputableInPolyTime D enc encIds) :
    ComputableInPolyTime (fun a => program (x a) (D a)) enc DenseLP.Binary.encInstance := by
  have hjs := columns_time hx.fst' hx.snd'.snd'.fst'.length_list'
  have hu := listAppend' (nonnegative_time.map.comp hjs) (rows_time hx hd)
  have hrs := product_time hu (const (encOut := encList encBool) [false,true])
  have hm := mapWith entry_time (snd enc encOriented) (hjs.comp (fst enc encOriented))
  exact (mapWith hm id' hrs).prod ((rhs_time.map.comp hrs).prod (prices_time hx hd))

end ThinTrees.Runtime.Deletion
