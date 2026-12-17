module
public import BHPT.AtomTupleCounting

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary Coins Nibble
variable {v g : Nat}

def nearPortNames (E : Name v g→List (Name v g)) (p : NativePort v g) : List (Name v g) :=
  let z := atomPair (literalPort p)
  walkBall E 2 z.1 ++ walkBall E 2 z.2

noncomputable def nearPortTips (E : Name v g→List (Name v g)) (p : NativePort v g)
    (x : Fin v) : Bool := by
  classical
  exact decide (Sum.inl x∈nearPortNames E p)

theorem near_tip_cardinality (E : Name v g→List (Name v g)) (p : NativePort v g)
    (D : Nat) (cap : ∀ x,(E x).length≤D) :
    (List.finRange v).countP (nearPortTips E p)≤2*(D+1)^2 := by
  classical
  let L := (List.finRange v).filter (nearPortTips E p)
  rw [List.countP_eq_length_filter]
  have e : L.length≤(nearPortNames E p).length := by
    apply injective_image_le L _ Sum.inl ((List.nodup_finRange _).filter _)
    · intro a b _ _ e
      exact Sum.inl.inj e
    · intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
  apply Nat.le_trans e
  unfold nearPortNames
  rw [List.length_append]
  have a := walk_ball_length E D cap 2 (atomPair (literalPort p)).1
  have b := walk_ball_length E D cap 2 (atomPair (literalPort p)).2
  omega

/-- A variable color tag must carry a genuinely free coordinate.
Tags all of whose labels have already been specified are not
included in this list; they are handled as the fixed factors. -/
structure VariableTagSite (v g : Nat) where
  coord : Nat
  port : List (Fin v)→NativePort v g

theorem variable_tag_hits_near_tip (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x)
    (p : NativePort v g) (t : VariableTagSite v g) (T : List (Fin v)) (x : Fin v)
    (atX : T[t.coord]?=some x)
    (endp : (Sum.inl x : Name v g)=(atomPair (literalPort (t.port T))).1 ∨
      (Sum.inl x : Name v g)=(atomPair (literalPort (t.port T))).2)
    (use : p∈nativeForecastNeighborhood B (t.port T)) :
    anyAt t.coord (nearPortTips E p) T=true := by
  classical
  have q := pair_reverse (hub_incidence_symm home) (native_forecast_proxy B home names (t.port T) p use)
  have mem : (Sum.inl x : Name v g)∈nearPortNames E p := by
    unfold nearPortNames
    rcases q with q|q <;> rcases endp with e|e
    · exact List.mem_append_left _ (within_walk_ball E covered _ _ _ (e.symm ▸ q.1))
    · exact List.mem_append_right _ (within_walk_ball E covered _ _ _ (e.symm ▸ q.2))
    · exact List.mem_append_right _ (within_walk_ball E covered _ _ _ (e.symm ▸ q.2))
    · exact List.mem_append_left _ (within_walk_ball E covered _ _ _ (e.symm ▸ q.1))
  unfold anyAt
  rw [atX]
  exact decide_eq_true mem

/-- The literal variable tag arrays in (C): one coordinate must
land near the influencing protection address, losing one power of
host order, irrespective of the number of other free positions. -/
theorem native_tuple_forecast_read_count (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat)
    (cap : ∀ x,(E x).length≤D)
    (p : NativePort v g) (d : Nat) (S : List (VariableTagSite v g)) (legal : List (Fin v)→Bool)
    (indices : ∀ t∈S,t.coord<d)
    (endpoint : ∀ T∈labelTuples v d,legal T=true→∀ t∈S,∃ x : Fin v,T[t.coord]?=some x ∧
      ((Sum.inl x : Name v g)=(atomPair (literalPort (t.port T))).1 ∨
        (Sum.inl x : Name v g)=(atomPair (literalPort (t.port T))).2)) :
    (labelTuples v d).countP (fun T => legal T && S.any (fun t =>
      by classical exact decide (p∈nativeForecastNeighborhood B (t.port T))))
      ≤S.length*(2*(D+1)^2)*v^(d-1) := by
  classical
  let F := S.map fun t => (t.coord,nearPortTips E p)
  have mono : (labelTuples v d).countP (fun T => legal T && S.any (fun t =>
      by classical exact decide (p∈nativeForecastNeighborhood B (t.port T))))≤
      (labelTuples v d).countP (fun T => F.any (fun q => anyAt q.1 q.2 T)) := by
    apply List.countP_mono_left
    intro T hT ht
    have ⟨hL,hs⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨t,ht,pr⟩ := List.any_eq_true.mp hs
    obtain ⟨x,atX,ep⟩ := endpoint T hT hL t ht
    have good := variable_tag_hits_near_tip B home names E covered p t T x atX ep (of_decide_eq_true pr)
    exact List.any_eq_true.mpr ⟨(t.coord,nearPortTips E p),List.mem_map.mpr ⟨t,ht,rfl⟩,good⟩
  have bd := tuple_union_read_count v d F (fun u hu => by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact indices t ht)
  have total : (F.map fun s => ((List.finRange v).countP s.2)*v^(d-1)).sum≤
      S.length*(2*(D+1)^2)*v^(d-1) := by
    unfold F
    simp only [List.map_map,Function.comp_def]
    rw [DegreeLedger.sum_map_const]
    calc
      _ = S.length*((List.finRange v).countP (nearPortTips E p)*v^(d-1)) := Nat.mul_comm ..
      _ ≤ S.length*((2*(D+1)^2)*v^(d-1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (near_tip_cardinality E p D cap))
      _ = _ := (Nat.mul_assoc ..).symm
  exact Nat.le_trans mono (Nat.le_trans bd total)

end BHPT.AtomPrep.PinMerge
