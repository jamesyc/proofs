module
public import BHPT.TerminalPhysicalOldNative
public import BHPT.TerminalPhysicalInteriorNative
public import BHPT.TerminalOrdinaryDefect

@[expose] public section

/-! Price the leading physical demand on the undirected edge, retaining both
orientations of the primary pins. Only initially clipped guests pay the defect. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (H : BulkBoard R v c)

noncomputable def pairPlan (f : Edge v) : Rat :=
  H.sourcePlan (H.firstFare f.high f.low) f.high +
  H.sourcePlan (H.firstFare f.low f.high) f.low

theorem pairPlan_nonneg (f : Edge v) : 0 ≤ H.pairPlan f := by
  rw [pairPlan,H.ideal_fare,H.ideal_fare]
  apply Rat.add_nonneg <;> apply sum_nonneg <;> intro a _ <;> split
  all_goals first | exact (H.cell a).source.joint_nonneg _ | exact Rat.le_refl

theorem ideal_contact_count (f : Edge v) :
    ((List.finRange g).map fun i => H.before.interiorLoad i f.low f.high).sum + H.pairPlan f =
    ((List.finRange D.jobs.length).map fun a =>
      (RootedBulk.ordinarySize (S:=H.job a):Rat) * joint (H.cell a).source f.low f.high).sum := by
  rw [pairPlan,H.ideal_fare,H.ideal_fare]
  simp only [H.interior_before, wanted]
  rw [all_guests,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold RootedBulk.ordinarySize joint
  by_cases h : 0 < (H.job a).fixed
  · simp only [h,ite_true,Rat.natCast_add,Rat.natCast_ofNat]
    grind
  simp [h]
  grind

theorem ordinary_le_job (a : Fin D.jobs.length) :
    (RootedBulk.ordinarySize (S:=H.job a):Rat) ≤ ((H.job a).graph.edges.length:Rat) := by
  have e := (H.cell a).root.split_edges.length_eq
  simp only [List.length_append,List.length_map,List.length_finRange] at e
  change (H.job a).inside.length+(H.job a).fixed=(H.job a).graph.edges.length at e
  apply Rat.natCast_le_natCast.mpr
  unfold RootedBulk.ordinarySize
  split <;> omega

noncomputable def clippedMass (S : List (Fin g)) : Rat :=
  ((List.finRange D.jobs.length).map fun a =>
    if (H.job a).guest ∈ S then (RootedBulk.ordinarySize (S:=H.job a):Rat) else 0).sum

theorem clipped_cap (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (S : List (Fin g)) (v0 : 0<v) :
    H.clippedMass S ≤ (S.length:Rat)*(3*(v:Rat)) := by
  let bad := fun a (_ : Fin v) => decide ((H.job a).guest ∈ S)
  have h := H.damaged_guests_cap cost within S bad (fun _ _ t => of_decide_eq_true t)
  have e : (v:Rat)*H.clippedMass S = H.damagedRoles bad := by
    rw [clippedMass,←rat_sum_map_scale,damagedRoles]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases p : (H.job a).guest ∈ S
    · have k : (List.finRange v).filter (bad a) = List.finRange v :=
        List.filter_eq_self.mpr (fun _ _ => decide_eq_true p)
      rw [ite_eq_left p,k,List.length_finRange,Rat.mul_comm]
    have k : (List.finRange v).filter (bad a) = [] :=
      List.filter_eq_nil_iff.mpr (fun _ _ h => p (of_decide_eq_true h))
    simp [k,p]
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr v0)
  rw [e]
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge Decomp
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) (X : U.Scaffold v)

theorem pin_type_owned (a : Fin D.jobs.length) :
    R.pinType X a=none ∨ ∃ h∈X.hub,R.pinType X a=some h.site ∧ h.guest=(D.job a).1 := by
  by_cases h : ∃ u,R.Held X a u
  · obtain ⟨u,hu⟩:=h
    refine .inr ⟨u.val,u.property,R.has_type X hu,?_⟩
    obtain ⟨j,guest,_⟩:=hu
    exact (X.hub_guest u).trans guest
  exact .inl (R.none_type X (fun u e => h ⟨u,e⟩))

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

open PinMerge Decomp Binary Coins Nibble PinColor
variable {v g c K n w D₀ : Nat} {F : Family g} {U D : AtomDecomposition F K} {R : D.Expansion}
    {X : U.Scaffold v} {J : TipBook R X n} {limit : Fin g → Nat}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)

theorem unclipped_joint (a : Fin D.jobs.length) (mh : (D.job a).1∉J.book.badGuests)
    (y z : Fin v) : BulkBoard.joint (J.seat.law a) y z = 2*T.colors.ideal y z := by
  have good : ∀ x,J.book.allowed (R.pinType X a) x = true := by
    rcases R.pin_type_owned X a with h|⟨u,mu,h,eq⟩
    · rw [h]
      exact J.book.normal_all
    rw [h]
    exact J.book.healthy J.regular mu _ eq mh
  have id := (J.book.cut_law_all J.v0 J.b0 J.b1 J.m1 (R.pinType X a) good).2.2
  change (J.seat.law a).joint = _ at id
  rw [BulkBoard.joint,id,SColorTargets.ideal,T.stock_exact,J.book.symm (R.pinType X a) y z,
    ←T.stock]
  have cancel := Rat.mul_inv_cancel C.stock (Rat.ne_of_gt SColorTargets.stock_pos)
  have two := Rat.mul_inv_cancel (2:Rat) (by decide)
  simp only [Rat.div_def]
  grind

/-- Only the common undirected ideal is used: neither directed source law
is required to match the target. The deficit from initial clipping is at
most 12 M v per affected guest, independently of the atom-size limit. -/
theorem native_ideal_cap (H : BulkBoard R v c) (seat : H.before=J.seat)
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (degree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤D₀) (f : Edge v) :
    ((List.finRange g).map fun i=>J.seat.interiorLoad i f.low f.high).sum + H.pairPlan f ≤
      2*(normalCount (J:=J) R:Rat)*T.colors.ideal f.low f.high +
        12*J.M*(v:Rat)*((J.a*D₀:Nat):Rat) := by
  rw [←seat,H.ideal_contact_count]
  let q := T.colors.ideal f.low f.high
  have q0 : 0≤2*q := Rat.mul_nonneg (by decide)
    (Rat.le_trans (Rat.le_of_lt C.δ0) (T.colors.ideal_floor _ _))
  have m0 : 0≤4*J.M := Rat.mul_nonneg (by decide) (Rat.le_trans (by decide) J.m1)
  have h := rat_sum_map_le (List.finRange D.jobs.length)
    (fun a => (RootedBulk.ordinarySize (S:=H.job a):Rat) *
      BulkBoard.joint (H.cell a).source f.low f.high)
    (fun a => 2*q*((H.job a).graph.edges.length:Rat) +
      4*J.M*(if (H.job a).guest ∈ J.book.badGuests then
        (RootedBulk.ordinarySize (S:=H.job a):Rat) else 0)) (fun a _ => by
        have law : (H.cell a).source=J.seat.law a :=
          congrArg (fun Z : SeatPlan R v => Z.law a) seat
        rw [law]
        by_cases bad : (H.job a).guest ∈ J.book.badGuests
        · rw [ite_eq_left bad]
          have two := BulkBoard.sum_le ((J.bounded a).joint f.low f.high)
            ((J.bounded a).joint f.high f.low)
          have est := Rat.mul_le_mul_of_nonneg_left two
            (Rat.natCast_nonneg (a:=RootedBulk.ordinarySize (S:=H.job a)))
          have pay := Rat.mul_nonneg q0 (Rat.natCast_nonneg (a:=(H.job a).graph.edges.length))
          unfold BulkBoard.joint
          grind
        rw [ite_eq_right bad,Rat.mul_zero,Rat.add_zero,T.unclipped_joint a bad,Rat.mul_comm]
        exact Rat.mul_le_mul_of_nonneg_left (H.ordinary_le_job a) q0)
  rw [rat_sum_map_add,rat_sum_map_scale,rat_sum_map_scale] at h
  have inv : (normalCount (J:=J) R:Rat) =
      ((List.finRange D.jobs.length).map fun a => ((H.job a).graph.edges.length:Rat)).sum := by
    rw [normal_count_table (J:=J) H.label H.slots H.edges,Orientation.series_map,
      cast_sum_nat,List.map_map]
    rfl
  have amt := H.clipped_cap cost within J.book.badGuests J.v0
  have count := Rat.natCast_le_natCast.mpr (J.book.few_bad degree)
  have total := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans amt
    (Rat.mul_le_mul_of_nonneg_right count
      (Rat.mul_nonneg (by decide : (0:Rat)≤3) Rat.natCast_nonneg))) m0
  unfold BulkBoard.clippedMass at total
  rw [inv]
  unfold q at h
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
