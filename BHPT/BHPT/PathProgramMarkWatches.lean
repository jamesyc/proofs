module
public import BHPT.PathProgramMarkMenu
public import BHPT.PathProgramMarkInvoice

@[expose] public section

namespace BHPT.AtomPrep.Parity.Groups
open PinMerge PathCase RawThin PinColor Nibble Coins
variable {g v j : Nat} {S : Fin j→AtomTemplate v g} (J : Groups g)
  (ω : RawAddress v g→Bool) (mark : BulkMark S)

def Asked (I : List (Fin g)) := I=J.first ∨ I=J.second ∨ I=J.third ∨ I=J.rows
theorem asked_unique {J : Groups g} {I : List (Fin g)} (h : J.Asked I) : I.Nodup := by
  have d := List.nodup_append.mp J.distinct
  rcases h with rfl|rfl|rfl|rfl
  · exact (List.nodup_append.mp d.1).1
  · exact (List.nodup_append.mp d.1).2.1
  · exact d.2.1
  exact J.distinct

noncomputable def watchColumns (I : List (Fin g)) (nd : I.Nodup) :=
  (List.finRange v).flatMap fun y=>(OneTwo (List.finRange v)).map (pathColWatch ω mark I nd y)
noncomputable def watchRows :=
  (List.finRange g).flatMap fun i=>(List.finRange v).map (pathRowWatch (rawGraph ω) mark i)

noncomputable def markWatches :=
  watchRows ω mark ++ (watchColumns ω mark J.first (asked_unique (J:=J) (.inl rfl)) ++
    (watchColumns ω mark J.second (asked_unique (J:=J) (.inr (.inl rfl))) ++
    (watchColumns ω mark J.third (asked_unique (J:=J) (.inr (.inr (.inl rfl)))) ++
      watchColumns ω mark J.rows J.distinct)))

theorem watch_row_in (i : Fin g) (x : Fin v) :
    pathRowWatch (rawGraph ω) mark i x∈J.markWatches ω mark :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩)

theorem watch_col_in {I : List (Fin g)} (asked : J.Asked I) (y : Fin v)
    (Z : List (Fin v)) (zs : Z.Nodup) (small : Z.length≤2) :
    pathColWatch ω mark I (asked_unique asked) y Z∈J.markWatches ω mark := by
  have m : pathColWatch ω mark I (asked_unique asked) y Z∈watchColumns ω mark I (asked_unique asked) :=
    List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map.mpr
      ⟨Z,OneTwo.full (fun _ _=>List.mem_finRange _) zs small,rfl⟩⟩
  refine List.mem_append_right _ ?_
  rcases asked with rfl|rfl|rfl|rfl
  · exact List.mem_append_left _ m
  · exact List.mem_append_right _ (List.mem_append_left _ m)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m))

theorem watches_meter {u : Rat} (wide : 1≤u) :
    ∀ W∈J.markWatches ω mark,BulkMeter S u W := by
  have box (p : Bool) : Box (indicator p) u := by
    apply Box.weaken _ wide
    cases p <;> constructor <;> decide
  have col (I : List (Fin g)) (nd : I.Nodup) :
      ∀ W∈watchColumns ω mark I nd,BulkMeter S u W := by
    intro W m
    obtain ⟨y,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨Z,_,rfl⟩ := List.mem_map.mp m
    refine BulkMeter.column (colSites I y) (colSites_nd I y nd) mark
      (fun i _=>indicator (Z.all (rawAllowed ω i))) (fun _ _=>box _) y ?_
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    rfl
  intro W m
  simp only [markWatches,List.mem_append] at m
  rcases m with m|m|m|m|m
  · obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    refine BulkMeter.row (rowSites i) (rowSites_nd i) mark
      (fun _ y=>indicator (AdjBit (rawGraph ω) x y)) (fun _ _=>box _) i ?_
    intro z hz
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    rfl
  · exact col _ _ _ m
  · exact col _ _ _ m
  · exact col _ _ _ m
  exact col _ _ _ m

theorem watches_count (v16 : 16≤v) (few : g≤2*v) :
    (J.markWatches ω mark).length≤v^4 := by
  have m (I : List (Fin g)) (nd : I.Nodup) : (watchColumns ω mark I nd).length≤3*v^3 := by
    have z := OneTwo.size (List.finRange v)
    rw [List.length_finRange] at z
    have lo := Nat.mul_le_mul_left v (show 1≤v by omega)
    rw [Nat.mul_one] at lo
    have q := Nat.mul_le_mul_left v (show (OneTwo (List.finRange v)).length≤3*(v*v) by omega)
    rw [Nat.mul_left_comm v 3] at q
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (v*v) v]
    simpa [watchColumns,List.length_flatMap,List.map_const',List.sum_replicate_nat] using q
  have a := m J.first (asked_unique (J:=J) (.inl rfl))
  have b := m J.second (asked_unique (J:=J) (.inr (.inl rfl)))
  have f := m J.third (asked_unique (J:=J) (.inr (.inr (.inl rfl))))
  have d := m J.rows J.distinct
  have body : g*v≤2*v^3 := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ few)
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have r : (watchRows ω mark).length=g*v := by
    simp [watchRows,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  have q := Nat.mul_le_mul_left (v^3) v16
  rw [show v^4=v^3*v from Nat.pow_succ _ _]
  simp only [markWatches,List.length_append,r]
  omega

end BHPT.AtomPrep.Parity.Groups
