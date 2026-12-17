module
public import BHPT.PathChestSlotPairs

@[expose] public section

/-! Each guest contributes exactly one directed anchor test iff one
of its genuine E endpoints is x and label y is still free for it. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)


def directedPin (x y : Fin (hostOrder b)) (a : Fin t) : Rat :=
  if atEnd E a x && E.free (E.origin a).1 y then 1 else 0

theorem split_pins (e : Edge (hostOrder b)) (a : Fin t) :
    pairedRead E e rawPins a =
      directedPin E e.low e.high a + directedPin E e.high e.low a := by
  have h := E.apart a
  simp only [pairedRead,rawPins,frameAt,tally,directedPin,atEnd,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq]
  grind only

theorem anchor_per_guest (x y : Fin (hostOrder b)) (s : Fin m) :
    ((jobsAt E s).map (directedPin E x y)).sum =
      if ((jobsAt E s).any fun a => atEnd E a x) && E.free s y then 1 else 0 := by
  have obs : (jobsAt E s).map (directedPin E x y) =
      (jobsAt E s).map (fun a => if atEnd E a x then (if E.free s y then (1:Rat) else 0) else 0) := by
    apply List.map_congr_left
    intro a ha
    cases h : atEnd E a x <;> simp [directedPin,(job_mem E a s).mp ha,h]
  rw [obs,←sum_filter_as_ite _ _ (fun _ => if E.free s y then (1:Rat) else 0),rat_sum_const]
  have cap := guest_end_count E s x
  cases present : (jobsAt E s).any (fun a => atEnd E a x)
  · have empty : (List.filter (fun a => atEnd E a x) (jobsAt E s))=[] :=
      List.filter_eq_nil_iff.mpr fun a ha f =>
        Bool.false_ne_true (present.symm.trans (List.any_eq_true.mpr ⟨a,ha,f⟩))
    simp [empty,Rat.zero_mul]
  · obtain ⟨a,ha,f⟩ := List.any_eq_true.mp present
    have pos := List.length_pos_of_mem (show a∈(jobsAt E s).filter (fun a => atEnd E a x) from List.mem_filter.mpr ⟨ha,f⟩)
    have one : (List.filter (fun a => atEnd E a x) (jobsAt E s)).length=1 := by omega
    simp [one,Rat.one_mul]

theorem directed_anchors (x y : Fin (hostOrder b)) :
    ((List.finRange t).map (directedPin E x y)).sum = ((anchorGuests E x y).length:Rat) := by
  rw [regroup_jobs E]
  have h := rat_sum_const (anchorGuests E x y) 1
  rw [Rat.mul_one] at h
  rw [←h,anchorGuests,sum_filter_as_ite]
  apply congrArg List.sum
  exact List.map_congr_left fun s _ => anchor_per_guest E x y s

theorem eligible_pins (e : Edge (hostOrder b)) :
    supportPins E e = ((anchorGuests E e.low e.high).length:Rat) +
      ((anchorGuests E e.high e.low).length:Rat) := by
  rw [supportPins,funext (split_pins E e),rat_sum_map_add,directed_anchors,directed_anchors]

end BHPT.PathCase.StageG
