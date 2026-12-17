module
public import BHPT.PathChestSlotCensus

@[expose] public section

/-! The guest incidence observable is a physical singleton-star read
with a fixed predicate, hence legal on the very same D draw. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)


def anchorGate (s : Fin m) (y : Fin (hostOrder b)) :=
  (jobsAt E s).any (fun a => atEnd E a y)

private theorem hit_column (x u : Fin (hostOrder b)) :
    ((List.finRange (hostOrder b)).map fun y =>
      if y==u then tally (G.Adj x y) else 0).sum = tally (G.Adj x u) := by
  rw [←sum_filter_as_ite, List.filter_beq,
    (List.nodup_finRange _).count_of_mem (List.mem_finRange u)]
  simp [Rat.add_zero]

private theorem endpoint_hits (s : Fin m) (x : Fin (hostOrder b)) (f : E.free s x=true)
    (a : Fin t) (ha : a∈jobsAt E s) :
    ((List.finRange (hostOrder b)).map fun y =>
      tally (G.Adj x y) * directedPin E y x a).sum = endsTouch (originPiece E a) x := by
  change _ = tally (G.Adj x (E.start a)) + tally (G.Adj x (E.stop a))
  rw [←hit_column x (E.start a),←hit_column x (E.stop a),←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have ne := E.apart a
  simp only [directedPin,atEnd,(job_mem E a s).mp ha,f,Bool.and_true,Bool.or_eq_true,beq_iff_eq]
  grind only

theorem guest_hit_menu (s : Fin m) (x : Fin (hostOrder b)) (f : E.free s x=true) :
    guestHits E s x =
      ((PathMenu.eligible G (k:=0) (fun _ => anchorGate E s) 0 [x]).length:Rat) := by
  have z := rat_sum_const (PathMenu.eligible G (k:=0) (fun _ => anchorGate E s) 0 [x]) 1
  rw [Rat.mul_one] at z
  have u := rat_sum_map_swap (List.finRange (hostOrder b)) (jobsAt E s)
    (fun y a => tally (G.Adj x y) * directedPin E y x a)
  rw [List.map_congr_left (endpoint_hits E s x f)] at u
  rw [←z,guestHits,←u,PathMenu.eligible,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  rw [rat_sum_map_scale,anchor_per_guest E y x s,f]
  have eq := flip G x y
  have p := adjBit_true G x y
  simp only [List.all_cons,List.all_nil,Bool.and_true,eq,anchorGate,tally]
  grind only

end BHPT.PathCase.StageG
