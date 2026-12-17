module
public import BHPT.TerminalMarkedPinEnroll
public import BHPT.TerminalNativePinColumns
public import BHPT.AtomPinTapeCredit

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinSample Binary TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)

/-- Count exactly the original marked parent IDs in each active hub,
then divide by that hub's original pin quota. The ratio is at most
one, independently of the least quota or number of unused slots. -/
noncomputable def markedPinPrice (k : BulkKeep v g) (x : Fin v) :
    BulkHubPrice A.hub where
  weight := (J.pinMarkWeight k x).rowMass
  cap := 1
  cap0 := by decide
  small := by
    intro h mem
    let a : A.HostHub := ⟨h,mem⟩
    rw [(J.pinMarkWeight k x).row_mass a]
    have p := Rat.natCast_pos.mpr (O.active h mem)
    have H := series_le (J.pinMarkWeight k x a) (fun _=>1) (J.pin_mark_unit k x a)
    have t : Series (fun _ : Fin h.pins=>1)=h.pins := by
      rw [Orientation.series_map,DegreeLedger.sum_map_const,List.length_finRange,Nat.one_mul]
    rw [t] at H
    have i := Rat.le_of_lt (Rat.inv_pos.mpr p)
    have up := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr H) i
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)] at up
    exact ⟨by have l := Rat.mul_nonneg (Rat.natCast_nonneg
      (a:=Series (J.pinMarkWeight k x a))) i; grind,up⟩

/-- Convert the literal marked column on the selected tape to its
ordered-draw mean. The only gap is the physical quota inflation;
the unmarked degree column is never used. -/
theorem marked_pin_drift_from_column (M : BulkSelection O)
    {mask : HubPlacement v g→Fin v→Bool} (same : O.mask=mask)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (tag : Fin c) (y x : Fin v) :
    let C := (J.markedPinPrice O M.k x).column O.order O.unique D₀ degree tag y
    let column := (v:Rat)*scoreOf (C.late P M.d M.k M.ω) M.σ
    let μ := (M.namedStock same).fixedDrift (J.pinMarkWeight M.k x) y
    μ≤column ∧ column≤(1+2*M.ζ)*μ := by
  intro C column μ
  let W := J.pinMarkWeight M.k x
  let B := M.namedStock same
  let f (h : A.HostHub) := (Series (W h):Rat)*BulkWinner.occupied P M.d M.k M.ω h.val y
  let p (h : A.HostHub) := (h.val.pins:Rat)
  let q (h : A.HostHub) := ((B.fibre h).bank.length:Rat)
  have act (h : A.HostHub) : 0<p h := Rat.natCast_pos.mpr (O.active h.val h.property)
  have le (h : A.HostHub) : p h≤q h :=
    Rat.natCast_le_natCast.mpr (B.fibre h).enough
  have atip (h : A.HostHub) :
      BulkWinner.occupied P M.d M.k M.ω h.val y=
        indicator ((B.fibre h).bank.any (fun k=>decide ((B.copyName k).tip=y))) :=
    BulkWinner.at_tip P M.d M.k M.ω (rosterHome A.hub) O.named h.val y
  have μeq : μ=(A.hub.attach.map fun h=> f h*(q h)⁻¹).sum := by
    unfold μ
    rw [FrozenHubCopies.fixed_drift_indicator]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    dsimp only [f,q]
    rw [←atip h]
  have ceq : column=(A.hub.attach.map fun h=> f h*(p h)⁻¹).sum := by
    dsimp only [column,C]
    rw [BulkHubPrice.score,←Rat.mul_assoc,Rat.mul_inv_cancel _
      (Rat.ne_of_gt (Rat.natCast_pos.mpr O.order)),Rat.one_mul]
    rw [←List.attach_map_val]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    dsimp only [p,f,markedPinPrice,Function.comp_def]
    rw [W.row_mass h]
    grind
  have nonneg (h : A.HostHub) : 0≤f h := by
    unfold f BulkWinner.occupied indicator
    split <;> simp only [Rat.mul_one,Rat.mul_zero,Rat.le_refl,Rat.natCast_nonneg]
  have up (h : A.HostHub) : q h≤(1+2*M.ζ)*p h := by
    have k := M.upper h.val h.property
    have e : (q h:Rat)=(P.bank.selectedHubCount P.rounds M.d M.k (rosterHubTest h.val) M.ω:Rat) := by
      unfold q
      change ((nativeHubSelectedCopies P.bank P.rounds M.d M.k M.ω h.val).length:Rat)=_
      rw [native_hub_selected_copies_length]
    change (p h)⁻¹*_≤_ at k
    rw [←e] at k
    have b := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt (act h))
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (act h)),Rat.one_mul] at b
    exact Rat.mul_comm (p h) (1+2*M.ζ) ▸ b
  rw [μeq,ceq,←rat_sum_map_scale]
  constructor <;> apply rat_sum_map_le <;> intro h _
  · have q0 : 0<q h := by have a := act h; have b := le h; grind
    have hp := Rat.le_of_lt (Rat.inv_pos.mpr (act h))
    have a := Rat.mul_le_mul_of_nonneg_left (le h) hp
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (act h))] at a
    have b := Rat.mul_le_mul_of_nonneg_left a (nonneg h)
    apply Rat.le_of_mul_le_mul_right _ q0
    change (f h*(q h)⁻¹)*q h≤(f h*(p h)⁻¹)*q h
    have c := Rat.inv_mul_cancel (q h) (Rat.ne_of_gt q0)
    grind
  · have q0 : 0<q h := by have a := act h; have b := le h; grind
    have hp := Rat.le_of_lt (Rat.inv_pos.mpr (act h))
    have a := Rat.mul_le_mul_of_nonneg_left (up h) hp
    have b : (p h)⁻¹*((1+2*M.ζ)*p h)=1+2*M.ζ := by
      rw [Rat.mul_comm (1+2*M.ζ),←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (act h)),Rat.one_mul]
    rw [b] at a
    have e := Rat.mul_le_mul_of_nonneg_left a (nonneg h)
    apply Rat.le_of_mul_le_mul_right _ q0
    change (f h*(p h)⁻¹)*q h≤((1+2*M.ζ)*(f h*(q h)⁻¹))*q h
    have c := Rat.inv_mul_cancel (q h) (Rat.ne_of_gt q0)
    grind

end BHPT.AtomPrep.AtomDecomposition.TipBook
