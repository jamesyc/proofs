module
public import BHPT.PathChestSlotGroups

@[expose] public section

/-! Physical interior requests regroup exactly by their common unused
guest masks. The signed endpoint correction is retained in full. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)


theorem eligible_jobs (e : Edge (hostOrder b)) :
    supportCore E e =
      ((pairGuests E e).map fun s => ((jobsAt E s).length:Rat)).sum := by
  have h := in_pairs E e (fun _ => 1)
  simp only [rat_sum_const,Rat.mul_one] at h
  rw [←h,supportCore]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases h : E.free (E.origin a).1 e.low <;> cases k : E.free (E.origin a).1 e.high <;>
    simp [frameAt,tally,bothAllowed,h,k]

noncomputable def guestDiscrepancy (s : Fin m) (x : Fin (hostOrder b)) (d : Rat) :=
  guestHits E s x - 2*d*((jobsAt E s).length:Rat)

theorem guest_drift (s : Fin m) (x : Fin (hostOrder b)) (d : Rat) :
    ((jobsAt E s).map fun a => endsTouch (originPiece E a) x-2*d).sum =
      guestDiscrepancy E s x d := by
  rw [rat_sum_map_sub,rat_sum_const,guestDiscrepancy,guestHits,Rat.mul_comm ((jobsAt E s).length:Rat)]

private theorem raw_correction (e : Edge (hostOrder b)) (a : Fin t) (d : Rat) :
    pairedRead E e (fun z => z.rawDrift d) a =
      if bothAllowed E e (E.origin a).1 then
        (endsTouch (originPiece E a) e.low-2*d)+(endsTouch (originPiece E a) e.high-2*d)
      else 0 := by
  have f (x) : endsTouch (originPiece E a) x =
      tally (G.Adj x (E.start a)) + tally (G.Adj x (E.stop a)) := rfl
  unfold pairedRead frameAt rawDrift adjError bothAllowed
  rw [f,f]
  cases h : E.free (E.origin a).1 e.low <;> cases k : E.free (E.origin a).1 e.high <;>
    simp [h,k] <;> simp [tally] <;> grind only

theorem eligible_drift (e : Edge (hostOrder b)) (d : Rat) :
    supportDrift E e d =
      ((pairGuests E e).map fun s => guestDiscrepancy E s e.low d +
        guestDiscrepancy E s e.high d).sum := by
  have eq := funext (fun a => raw_correction E e a d)
  rw [supportDrift,eq,in_pairs E]
  simp only [rat_sum_map_add,guest_drift]

end BHPT.PathCase.StageG
