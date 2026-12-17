module
public import BHPT.AtomLiveTupleRows
public import BHPT.PinInnerConcentration

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble Binary
variable {v g c : Nat} {α : Type} [DecidableEq α]

def sourceNameBalls (E : Name v g→List (Name v g)) (r : Nat) (z : Name v g×Name v g) :
    List (Name v g) :=
  walkBall E r z.1++walkBall E r z.2

noncomputable def sourceTipMask (E : Name v g→List (Name v g)) (r : Nat) (z : Name v g×Name v g)
    (x : Fin v) : Bool := by
  classical
  exact decide (Sum.inl x∈sourceNameBalls E r z)

theorem source_tip_mask_count (E : Name v g→List (Name v g)) (r : Nat) (z : Name v g×Name v g)
    (D : Nat) (cap : ∀ x,(E x).length≤D) :
    (List.finRange v).countP (sourceTipMask E r z)≤2*(D+1)^r := by
  classical
  rw [List.countP_eq_length_filter]
  have e := injective_image_le ((List.finRange v).filter (sourceTipMask E r z))
    (sourceNameBalls E r z) Sum.inl ((List.nodup_finRange _).filter _)
    (fun _ _ q => Sum.inl.inj q)
    (fun x h => of_decide_eq_true (List.mem_filter.mp h).2)
  have a := walk_ball_length E D cap r z.1
  have b := walk_ball_length E D cap r z.2
  apply Nat.le_trans e
  unfold sourceNameBalls
  rw [List.length_append]
  omega

theorem pair_endpoint_source_mask (H : Name v g→Name v g→Prop)
    (E : Name v g→List (Name v g)) (cover : ∀ {x y},H x y→y∈E x)
    (r : Nat) {z w : Name v g×Name v g} (near : PairWithin H r z w)
    {x : Fin v} (isRole : (Sum.inl x : Name v g)=w.1 ∨ (Sum.inl x : Name v g)=w.2) :
    sourceTipMask E r z x=true := by
  classical
  apply decide_eq_true
  unfold sourceNameBalls
  rcases near with h|h <;> rcases isRole with e|e
  · exact List.mem_append_left _ (within_walk_ball E cover _ _ _ (e.symm ▸ h.1))
  · exact List.mem_append_right _ (within_walk_ball E cover _ _ _ (e.symm ▸ h.2))
  · exact List.mem_append_right _ (within_walk_ball E cover _ _ _ (e.symm ▸ h.2))
  · exact List.mem_append_left _ (within_walk_ball E cover _ _ _ (e.symm ▸ h.1))

/-- Concrete reverse-read budget. If an actual coin can only
read a port through one of the two graph balls around its source
pair of names, some genuinely free coordinate is restricted to
one of those balls. The exact tuple count loses one power. -/
theorem AtomTupleForecast.live_row_width (J : AtomTupleForecast v g c)
    (tag : NativePort v g×Fin c→ReadTerm α)
    (unit : ∀ t ω,0≤(tag t).eval ω ∧ (tag t).eval ω≤1)
    (H : Name v g→Name v g→Prop) (E : Name v g→List (Name v g))
    (cover : ∀ {x y},H x y→y∈E x) (D : Nat) (cap : ∀ x,(E x).length≤D)
    (r : Nat) (x : α) (src : Name v g×Name v g)
    (near : ∀ u,x∈(tag u).addresses→PairWithin H r src (atomPair (literalPort u.1))) :
    addressWidth (J.cutFamily tag unit) x≤
      ((J.tags.length*(2*(D+1)^r)*v^(J.free-1):Nat):Rat)*J.range := by
  classical
  letI : BEq α := instBEqOfDecidableEq
  let L := labelTuples v J.free
  let F := J.tags.map fun t => (t.1.coord,sourceTipMask E r src)
  let test := fun T : List (Fin v) => F.any (fun a => anyAt a.1 a.2 T)
  have hit (T : List (Fin v)) (hT : T∈L) (h : x∈(J.cutScore tag unit T).addresses) :
      J.legal T=true ∧ test T=true := by
    change x∈(if J.legal T then productReads ((J.tagsAt T).map tag) else []) at h
    by_cases l : J.legal T=true
    · rw [ite_eq_left l] at h
      obtain ⟨q,hq,asked⟩ := List.mem_flatMap.mp h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,atY,role⟩ := J.tagLabel T hT l t ht
      have bound := pair_endpoint_source_mask H E cover r (near (t.1.port T,t.2) asked) role
      change _ ∧ F.any (fun a => anyAt a.1 a.2 T)=true
      exact ⟨l,List.any_eq_true.mpr ⟨(t.1.coord,sourceTipMask E r src),List.mem_map.mpr ⟨t,ht,rfl⟩,by
        unfold anyAt
        rw [atY]
        exact bound⟩⟩
    · rw [ite_eq_right l] at h
      cases h
  have dims : ∀ t∈F,t.1<J.free := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact J.tagIndex q hq
  have b := tuple_union_read_count v J.free F dims
  change L.countP test≤_ at b
  have sums : (F.map fun s => ((List.finRange v).countP s.2)*v^(J.free-1)).sum≤
      J.tags.length*(2*(D+1)^r)*v^(J.free-1) := by
    unfold F
    simp only [List.map_map,Function.comp_def,DegreeLedger.sum_map_const]
    calc
      _ = J.tags.length*(((List.finRange v).countP (sourceTipMask E r src))*v^(J.free-1)) := Nat.mul_comm ..
      _ ≤ J.tags.length*((2*(D+1)^r)*v^(J.free-1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (source_tip_mask_count E r src D cap))
      _ = _ := (Nat.mul_assoc ..).symm
  have hrow : addressWidth (J.cutFamily tag unit) x≤(L.countP test:Rat)*J.range := by
    unfold addressWidth AtomTupleForecast.cutFamily
    rw [List.map_map]
    have t (T : List (Fin v)) (hT : T∈L) :
        (if x∈(J.cutScore tag unit T).addresses then (J.cutScore tag unit T).width else 0)≤
          if test T then J.range else 0 := by
      by_cases a : x∈(J.cutScore tag unit T).addresses
      · have e := hit T hT a
        rw [ite_eq_left a,ite_eq_left e.2]
        change (if J.legal T then J.range else 0)≤J.range
        rw [ite_eq_left e.1]
        exact Rat.le_refl
      · rw [ite_eq_right a]
        split <;> first | exact J.range0 | exact Rat.le_refl
    have w := rat_sum_map_le L _ _ t
    rw [←sum_filter_as_ite,rat_sum_const,←List.countP_eq_length_filter] at w
    exact w
  exact Rat.le_trans hrow (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_trans b sums)) J.range0)

theorem AtomTupleForecast.live_row_total (J : AtomTupleForecast v g c)
    (tag : NativePort v g×Fin c→ReadTerm α)
    (unit : ∀ t ω,0≤(tag t).eval ω ∧ (tag t).eval ω≤1)
    (U : List α) (nd : U.Nodup)
    (B : Nat) (count : ∀ t,(tag t).addresses.length≤B) :
    rangeTotal U (J.cutFamily tag unit)≤((v^J.free*(J.tags.length*B):Nat):Rat)*J.range := by
  letI : BEq α := instBEqOfDecidableEq
  unfold rangeTotal AtomTupleForecast.cutFamily
  rw [List.map_map]
  have h (T : List (Fin v)) (_ : T∈labelTuples v J.free) :
      (((U.filter fun x => decide (x∈(J.cutScore tag unit T).addresses)).length:Nat):Rat)*
        (J.cutScore tag unit T).width≤((J.tags.length*B:Nat):Rat)*J.range := by
    by_cases q : J.legal T=true
    · change (((U.filter fun x => decide (x∈(if J.legal T then productReads ((J.tagsAt T).map tag)
          else []))).length:Nat):Rat)*(if J.legal T then J.range else 0)≤_
      simp only [ite_eq_left q]
      apply Rat.mul_le_mul_of_nonneg_right _ J.range0
      apply Rat.natCast_le_natCast.mpr
      have a := List.Nodup.length_le_of_subset (nd.filter (fun x => decide (x∈
        productReads ((J.tagsAt T).map tag)))) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      apply Nat.le_trans a
      unfold productReads
      have b := flatMap_length_bound ((J.tagsAt T).map tag) ReadTerm.addresses B (fun t ht => by
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
        exact count t)
      simpa only [List.length_map,AtomTupleForecast.tagsAt] using b
    · change _*(if J.legal T then J.range else 0)≤_
      rw [ite_eq_right q,Rat.mul_zero]
      exact Rat.mul_nonneg Rat.natCast_nonneg J.range0
  have t := rat_sum_map_le (labelTuples v J.free) _ _ h
  rw [rat_sum_const,label_tuple_count] at t
  rw [Rat.natCast_mul,Rat.mul_assoc]
  exact t

end BHPT.AtomPrep.PinMerge
