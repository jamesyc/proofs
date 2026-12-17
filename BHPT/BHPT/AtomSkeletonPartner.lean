module
public import BHPT.AtomSkeletonShort

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

theorem fixed_home_in_union {H A : List (HubPlacement v g)} {i : Fin g} {x : Fin v}
    (m : rosterHome H i x) : rosterHome (H++A) i x := by
  obtain ⟨h,hm,hi,hx⟩ := m
  exact ⟨h,List.mem_append_left _ hm,hi,hx⟩

theorem new_home_in_union {H A : List (HubPlacement v g)} {i : Fin g} {x : Fin v}
    (m : rosterHome A i x) : rosterHome (H++A) i x := by
  obtain ⟨h,hm,hi,hx⟩ := m
  exact ⟨h,List.mem_append_right _ hm,hi,hx⟩

theorem SkeletonRun.new_is_not_fixed {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo A B} (run : SkeletonRun P todo A B)
    (start : ∀ i y,rosterHome A i y→¬rosterHome H i y) :
    ∀ i y,rosterHome B i y→¬rosterHome H i y := by
  induction run with
  | nil => exact start
  | @cons i todo A B y prob pass run ih =>
    apply ih
    intro j x m h
    have e := (roster_home_prepend [] A i j y x)
    simp only [List.nil_append] at e
    rcases e.mp m with old|new
    · exact start j x old h
    · rcases new with ⟨rfl,rfl⟩
      exact (allowed_skeleton_rules pass).2.2.2.1
        ⟨[.inl y],⟨fixed_home_in_union h,rfl⟩,by simp⟩

/-- No new nonhub placement can reuse a pair that co-occurs in
another guest. This is the literal physical-edge guarantee of
the incremental skeleton rule, with no assumption about old
hub-only pairs. -/
theorem SkeletonRun.no_copair {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo B} (run : SkeletonRun P todo [] B)
    {i j : Fin g} {x y : Fin v} (ij : i≠j) (xy : x≠y)
    (new : rosterHome B i x) (iy : rosterHome (H++B) i y)
    (jx : rosterHome (H++B) j x) (jy : rosterHome (H++B) j y) : False := by
  have empty (i : Fin g) (x : Fin v) (e : rosterHome [] i x) : ¬rosterHome H i x := by simp [rosterHome] at e
  have old : rosterHome H i x := by
    have h := run.short_pattern_is_old _ (short_pattern_4 i j x y ij xy) (fun p m => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact new_home_in_union new
      · exact jx
      · exact jy
      · exact iy) (i,x) (by simp)
    simpa only [List.append_nil] using h
  exact run.new_is_not_fixed empty i x new old

/-- At a label outside a guest's skeleton, at most one of that
guest's new images can co-occur with the label in other
skeletons. A common other guest gives a 4-pattern; different
other guests give a 6-pattern. This is the co-skeleton part of
the bad-partner estimate used for the ordinary atom tests. -/
theorem SkeletonRun.bad_partner_unique {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo B} (run : SkeletonRun P todo [] B)
    {i : Fin g} {x y z : Fin v} (zFree : ¬rosterHome (H++B) i z)
    (newx : rosterHome B i x) (newy : rosterHome B i y)
    (sharedx : ∃ j,rosterHome (H++B) j x ∧ rosterHome (H++B) j z)
    (sharedy : ∃ j,rosterHome (H++B) j y ∧ rosterHome (H++B) j z) : x=y := by
  by_cases xy : x=y
  · exact xy
  · exfalso
    obtain ⟨j,jx,jz⟩ := sharedx
    obtain ⟨k,ky,kz⟩ := sharedy
    have ij : i≠j := fun e => zFree (e.symm ▸ jz)
    have ik : i≠k := fun e => zFree (e.symm ▸ kz)
    have xz : x≠z := fun e => zFree (e ▸ new_home_in_union newx)
    have zy : z≠y := fun e => zFree (e.symm ▸ new_home_in_union newy)
    by_cases jk : j=k
    · subst k
      exact run.no_copair ij xy newx (new_home_in_union newy) jx ky
    · have empty (i : Fin g) (x : Fin v) (e : rosterHome [] i x) : ¬rosterHome H i x := by simp [rosterHome] at e
      have old : rosterHome H i x := by
        have h := run.short_pattern_is_old _ (short_pattern_6 i j k x z y ij ik jk xz xy zy) (fun p m => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl|rfl|rfl|rfl|rfl|rfl
          · exact new_home_in_union newx
          · exact jx
          · exact jz
          · exact kz
          · exact ky
          · exact new_home_in_union newy) (i,x) (by simp)
        simpa only [List.append_nil] using h
      exact run.new_is_not_fixed empty i x newx old

end BHPT.AtomPrep.PinMerge
