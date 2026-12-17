module
public import BHPT.PathCaseAPairColumnStock
public import BHPT.PathCaseAMarkedSeatStock

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (C : U.Trim) {R : C.body.Expansion} (S : SeatPlan R v)
    (mark : Fin C.body.jobs.length→Nat→Bool)

theorem path_predraw_interior_bound (within : ∀ i,(F i).order≤v)
    {c : Rat} (c0 : 0≤c)
    (joint : ∀ a y z,BulkBoard.joint (S.law a) y z≤c)
    (profile : ∀ a x y z,(S.profile a x).first y+(S.profile a x).first z≤c)
    (i : Fin g) (y z : Fin v) :
    S.pathPairInterior mark i y z≤c*(v:Rat) := by
  have k (a : Fin C.body.jobs.length) (u w : Nat) : S.pathPairKernel mark a y z u w≤c := by
    unfold pathPairKernel
    split
    · split
      · exact profile a _ y z
      · exact c0
    · exact joint a y z
  let width (a : Fin C.body.jobs.length) := ((C.body.chamber i a).length:Rat)
  let part (a : Fin C.body.jobs.length) := ((BulkSeed.emptyRow (R:=R) (S.witness a) a).inside.map
    fun t=>S.pathPairKernel mark a y z t.low.val t.high.val).sum
  have b := rat_sum_map_le (C.body.atGuest i) part (fun a=>c*width a) (fun a ma=>by
    let L := (BulkSeed.emptyRow (R:=R) (S.witness a) a).inside
    change (L.map fun t=>S.pathPairKernel mark a y z t.low.val t.high.val).sum≤_
    have u := rat_sum_map_le L _ (fun _=>c) (fun t _=>k a t.low.val t.high.val)
    rw [rat_sum_const] at u
    have cnt := S.inside_le_free a
    have eq := S.charged i ma
    rw [List.length_finRange] at eq
    have j := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (Nat.le_trans cnt (Nat.le_of_eq eq))) c0
    change c*(L.length:Rat)≤c*width a at j
    rw [Rat.mul_comm c] at j
    exact Rat.le_trans u j)
  rw [rat_sum_map_scale] at b
  have e : ((C.body.atGuest i).map width).sum=((C.body.seats i).length:Rat) := by
    simp only [AtomDecomposition.seats,List.length_flatMap,PinColor.cast_sum_nat,List.map_map,Function.comp_def,width]
  rw [e] at b
  have h := (C.path_seats_distinct i).length_le_of_subset (l₂:=List.finRange (F i).order)
    (fun a _=>List.mem_finRange a)
  rw [List.length_finRange] at h
  change S.pathPairInterior mark i y z≤_ at b
  exact Rat.le_trans b (Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.le_trans h (within i))) c0)

end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.PinMerge.PathInteriorProbe
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K r : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    {home : Fin g→Fin v→Prop} (Q : BulkGround home r)
    (P : BulkPaint v g c) (I : BulkInk c) (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)
    {ρ A : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (A0 : 0≤A)
    (v0 : 0<v) (cap : ∀ i y z,S.pathPairInterior mark i y z≤A*(v:Rat))

theorem path_interior_menu_eligible (d N W : Nat) (rad : d≤r)
    (rows : g≤2*v) (bound : (2*v:Nat)*amplitude v A ρ≤(N:Rat)) (width : 3≤W) :
    ∀ L∈menu Q P I S mark supply pos A0 v0 cap,L.Calibrated N ∧ L.Far home d ∧ L.arity+1≤W := by
  intro L m
  obtain ⟨y,_,inner⟩ := List.mem_flatMap.mp m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp inner
  exact ⟨calibrated Q P I S mark y z _ _ _ N rows bound,far Q P I S mark y z _ _ _ d rad,width⟩

end BHPT.AtomPrep.PinMerge.PathInteriorProbe
