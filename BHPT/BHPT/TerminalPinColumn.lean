module
public import BHPT.TerminalPinDegree
public import BHPT.AtomPinSetSum

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble PinColor
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
variable (A : BulkHubOffer P H)

namespace BulkHubOffer

/-- Read one indicator of actual selected copies for each original
hub, without a polylogarithmic weight from the least hub fibre. -/
def degreeUnit : BulkHubPrice H where
  weight h := (h.pins:Rat)
  cap := 1
  cap0 := by decide
  small h m := by
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (A.active h m)))]
    exact ⟨by decide,Rat.le_refl⟩

variable (D : Nat) (degree : ∀ a,(rosterIncidence H a).length≤D) (tag : Fin c)

def incomingColumn (y : Fin v) : BulkColumn v g c :=
  A.degreeUnit.column A.order A.unique D degree tag y

def incomingMenu : List (BulkColumn v g c) :=
  (List.finRange v).map (A.incomingColumn D degree tag)

theorem incoming_menu_size : (A.incomingMenu D degree tag).length=v := by
  simp only [incomingMenu,List.length_map,List.length_finRange]

theorem incoming_menu_ready (gsize : g≤2*v) (r : Nat) :
    ∀ Y∈A.incomingMenu D degree tag,
      Y.Calibrated (2*(D+1)) ∧ Y.Far (rosterHome H) r ∧ Y.arity=D+1 := by
  intro Y h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  exact ⟨A.degreeUnit.calibrated A.order A.unique D degree tag y _ gsize (by
      change (((2*(D+1):Nat):Rat)*1)≤_
      rw [Rat.mul_one]
      exact Rat.le_refl),
    A.degreeUnit.far A.order A.unique D degree tag y r,rfl⟩

theorem incoming_menu_mem (y : Fin v) :
    A.incomingColumn D degree tag y∈A.incomingMenu D degree tag :=
  List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩

theorem incoming_column_score (y : Fin v) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c) :
    scoreOf ((A.incomingColumn D degree tag y).late P d k ω) σ=
      (v:Rat)⁻¹*(H.map (fun h=>BulkWinner.occupied P d k ω h y)).sum := by
  unfold incomingColumn
  rw [A.degreeUnit.score A.order A.unique D degree tag y P d k ω σ]
  apply congrArg ((v:Rat)⁻¹*·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro h hm
  change (h.pins:Rat)*(h.pins:Rat)⁻¹*_=_
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (A.active h hm))),Rat.one_mul]

theorem incoming_column_estimate (y : Fin v) :
    (A.incomingColumn D degree tag y).Estimate P=
      (v:Rat)⁻¹*(H.map (fun h=>BulkWire.prediction P (BulkWinner.wire h y tag))).sum := by
  unfold BulkColumn.Estimate
  rw [←rat_sum_map_scale]
  conv => rhs; rw [←bulk_map_fin]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let h := H.get i
  have u : 0<(h.pins:Rat) := Rat.natCast_pos.mpr (A.active h (List.get_mem H i))
  change (v:Rat)⁻¹*((h.pins:Rat)*(h.pins:Rat)⁻¹)*
    ([BulkWinner.wire h y tag].map (BulkWire.prediction P)).prod=
    (v:Rat)⁻¹*BulkWire.prediction P (BulkWinner.wire h y tag)
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt u)]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]

def incomingMasked (y : Fin v) : Rat :=
  (H.map (fun h=>targetCredit A.mask (rosterBase A.profile) h y)).sum

def incomingIdeal (y : Fin v) : Rat :=
  (H.map (fun h=>rosterBase A.profile h y)).sum

/-- This is a signed, not merely upper, bound for the selected
roster. All copies and all addresses belong to the checked tape. -/
theorem incoming_selected (y : Fin v) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (p ζ η : Rat) (keep : P.keepRate=fun _=>p)
    (p0 : 0<p) (p1 : p≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ)
    (obs : Box (scoreOf ((A.incomingColumn D degree tag y).late P d k ω) σ-
      (A.incomingColumn D degree tag y).Estimate P) η) :
    Box ((H.map (fun h=>BulkWinner.occupied P d k ω h y)).sum-(1+ζ)*A.incomingMasked y)
      (η*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat)) := by
  rw [A.incoming_column_score,A.incoming_column_estimate] at obs
  have vn := Rat.le_of_lt (Rat.natCast_pos.mpr A.order)
  have a := obs.mul (show Box (v:Rat) (v:Rat) from ⟨by grind,Rat.le_refl⟩)
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr A.order))
  have fac (m n : Rat) : ((v:Rat)⁻¹*m-(v:Rat)⁻¹*n)*(v:Rat)=m-n := by grind
  rw [fac] at a
  have per h m := A.expected h m y tag p ζ keep p0 p1 z scale
  have f := sum_box H _ _ (fun h m=>per h m)
  rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_const] at f
  change Box (_-(1+ζ)*A.incomingMasked y) _ at f
  have q := a.add f
  have e : (H.length:Rat)*(1/((2^P.rounds:Nat):Rat))=(H.length:Rat)/((2^P.rounds:Nat):Rat) := by
    simp only [Rat.div_def,Rat.one_mul]
  rw [e] at q
  have finish (a b c : Rat) : a-b+(b-c)=a-c := by grind
  rwa [finish] at q

end BulkHubOffer
end BHPT.AtomPrep.PinMerge
