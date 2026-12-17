module
public import BHPT.PathCaseAPairIdealSplit

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)

theorem path_clipped_ideal_upper (H : BulkBoard R v c) (seat : H.before=S)
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v) (v0 : 0<v)
    (bad : List (Fin g)) (f : Edge v) {q b : Rat} (q0 : 0≤q) (b0 : 0≤b)
    (limit : ∀ a,BulkBoard.joint (S.law a) f.low f.high≤q+
      (if (H.job a).guest∈bad then b else 0)) :
    ((List.finRange g).map fun i=>S.pathPairInterior mark i f.low f.high).sum+S.pairTarget f ≤
      H.ordinaryEdges*q+3*b*(bad.length:Rat)*(v:Rat)+
        ((List.finRange D.jobs.length).map fun a=>S.pathMarkPatch mark a f.low f.high).sum := by
  rw [S.path_contact_ideal_split mark H seat f,rat_sum_map_add]
  let L := List.finRange D.jobs.length
  let A (a : Fin D.jobs.length) := (RootedBulk.ordinarySize (S:=H.job a):Rat)
  let full (a : Fin D.jobs.length) := ((H.job a).graph.edges.length:Rat)
  let affected (a : Fin D.jobs.length) := if (H.job a).guest∈bad then A a else 0
  have h := rat_sum_map_le L _ (fun a=>q*full a+b*affected a) (fun a _=>by
    have c := Rat.mul_le_mul_of_nonneg_left (limit a) (Rat.natCast_nonneg (a:=RootedBulk.ordinarySize (S:=H.job a)))
    have s := Rat.mul_le_mul_of_nonneg_left (H.ordinary_le_job a) q0
    change A a*(BulkBoard.joint (S.law a) f.low f.high)≤_
    change A a*(_ : Rat)≤A a*(q+_) at c
    change q*A a≤q*full a at s
    by_cases m : (H.job a).guest∈bad
    · simp only [m,ite_true,affected] at c ⊢
      grind
    · simp only [m,ite_false,affected,Rat.add_zero,Rat.mul_zero] at c ⊢
      grind)
  rw [rat_sum_map_add,rat_sum_map_scale,rat_sum_map_scale] at h
  have hc := Rat.mul_le_mul_of_nonneg_left (H.clipped_cap cost within bad v0) b0
  change b*(L.map affected).sum≤b*((bad.length:Rat)*(3*(v:Rat))) at hc
  change _+_≤(L.map full).sum*q+3*b*(bad.length:Rat)*(v:Rat)+_ 
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan
