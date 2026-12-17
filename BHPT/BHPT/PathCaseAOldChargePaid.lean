module
public import BHPT.PathCaseAOldChargeColumns
public import BHPT.PathCaseAOrigStart

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition
open FamilyAnchorState.NativeAnchorRun (loadBits loadMultiple degree_load_bits)
variable {v g K w l c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold v)

private theorem path_drift_cap {v b : Nat} {e δ m t : Rat}
    (v0 : 0<v) (m0 : 0≤m) (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (mass : t≤(v:Rat)*(v:Rat)) (budget : 3+2*m≤(b:Rat)) :
    (v:Rat)*(3*δ)+(1+e)*(m/(v:Rat)*t)≤(b:Rat)*(v:Rat) := by
  have vp := Rat.natCast_pos.mpr v0
  have vn := Rat.le_of_lt vp
  have a := Rat.mul_le_mul_of_nonneg_left mass
    (Rat.mul_nonneg m0 (Rat.le_of_lt (Rat.inv_pos.mpr vp)))
  change m/(v:Rat)*t≤m/(v:Rat)*((v:Rat)*(v:Rat)) at a
  rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt vp)] at a
  have f := Rat.mul_le_mul_of_nonneg_left a (by grind : 0≤1+e)
  have h := Rat.mul_le_mul_of_nonneg_right budget vn
  have d := Rat.mul_le_mul_of_nonneg_left d1 vn
  have y := Rat.mul_le_mul_of_nonneg_right e1 (Rat.mul_nonneg m0 vn)
  grind

section OnColor
variable {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D) (tag : Fin c)
    (M : BulkSelection A) {Z : List (Fin v)} {r : Nat} (same : A.mask=X.actualPinPool Z r)
    (few : g≤2*v) (logs : 16≤v.log2) (sc : AnchorScale w K v) (cheap : w≤(max 2 v.log2)^2)
    {b : Nat} (b0 : 0<b) {δ e : Rat} (e0 : 0≤e) (e1 : e≤1) (δ1 : δ≤1)
    (budget : 3+2*(P.bank.scale*A.upper)≤(b:Rat))
    (read : ∀ u∈S.pathLinkColumns X A Q low D degree tag,u.Read P M.d M.k M.ω M.σ δ e)

include Q low D degree tag few e0 e1 δ1 budget read in
theorem path_link_drift (y : Fin v) : (M.namedStock same).fixedDrift (S.pathLinkWeights X) y≤(b:Rat)*(v:Rat) := by
  let V := S.pathLinkPrice X A Q low
  have col := read _ (List.mem_map_of_mem (a:=y) (List.mem_finRange _))
  have h := V.pressure_shore A D degree tag y (S.pathLinkWeights X).row_mass_nonneg
    M.p M.q M.keep M.p1 (Rat.le_of_lt M.q0) M.q1 δ e e0 M.d M.k M.ω M.σ M.quota col
  change (A.frozen M.d M.k M.ω M.quota).fixedDrift (S.pathLinkWeights X) y≤_
  rw [A.drift_is_column]
  exact Rat.le_trans h (path_drift_cap A.order
    (Rat.mul_nonneg P.bank.scale_nonneg A.upper0) e0 e1 δ1 (S.path_link_mass X few) budget)

noncomputable def pathOldChargeMenu : List (PinSample.Alarm (M.namedStock same).stock) :=
  (M.namedStock same).degreePinMenu (S.pathLinkWeights X) logs b0 (S.path_link_pin_width X logs sc cheap)
    (S.path_link_drift X A Q low D degree tag M same few e0 e1 δ1 budget read)

theorem path_old_charge_menu_room :
    ((S.pathOldChargeMenu X A Q low D degree tag M same few logs sc cheap b0 e0 e1 δ1 budget read).map
      PinSample.Alarm.cost).sum<1/8 := by
  have p : 0<(2:Rat)^loadBits v := Rat.pow_pos (by decide)
  have x : 16*(v:Rat)<(2:Rat)^loadBits v := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=v)) (by decide : 0<16)
    have eq : 2^loadBits v=16*2^(v.log2+1) := by
      rw [show loadBits v=4+(v.log2+1) by unfold loadBits;omega,Nat.pow_add]
    rw [←eq] at h
    simpa only [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr h
  have mesh : (v:Rat)*(1/(2:Rat)^loadBits v)<1/16 := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p)
    rw [Rat.mul_assoc (v:Rat),Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  simp only [pathOldChargeMenu,FrozenHubCopies.degreePinMenu,List.map_map,Function.comp_def,
    FrozenHubCopies.degreePinAlarm,rat_sum_const,List.length_finRange]
  grind

theorem path_old_charge_paid {q : List (List (M.namedStock same).Copy)}
    (pass : ∀ a∈S.pathOldChargeMenu X A Q low D degree tag M same few logs sc cheap b0 e0 e1 δ1 budget read,
      a.signal q=false) (y : Fin v) :
    PinSample.fibreSum (((M.namedStock same).fixedScores (S.pathLinkWeights X) y).map Prod.snd) q
      ≤loadMultiple b*v :=
  Nat.le_of_lt ((M.namedStock same).degree_pin_pass _ logs b0 (S.path_link_pin_width X logs sc cheap)
    (S.path_link_drift X A Q low D degree tag M same few e0 e1 δ1 budget read) pass y)

end OnColor

theorem path_initial_charge_exact {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r)) {q : List (List B.Copy)}
    (paid : PinSample.Joint B.stock q) (y : Fin v) :
    w*labelMultiplicity (X.initialCharges (B.allocation paid)) y=
      w*X.oldPaid (anchorCharge S.D) [y]+
      PinSample.fibreSum ((B.fixedScores (S.pathLinkWeights X) y).map Prod.snd) q := by
  rw [X.old_credit_of_joint B paid r 0 0 y,Nat.mul_add,B.real_fixed_score paid,B.real_fixed_score paid]
  have eq : (S.D.nonhubSites.map (fun a=>if X.label a.1 a.2=y then
      sitePrice (anchorCharge S.D) a else 0)).sum=X.oldPaid (anchorCharge S.D) [y] := by
    simp only [Scaffold.oldPaid,List.mem_singleton]
  rw [eq]
  congr 1
  have e := SmallCore.mass_scale X.hub.attach w (fun h=>Series (fun j=>
    if ((B.allocation paid).assigned h j).tip=y then X.pinRow (anchorCharge S.D) h j else 0))
  unfold SmallCore.mass at e
  rw [←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [←series_mul]
  apply congrArg Series
  funext j
  let i := (X.pinSite h j).1
  let x := (X.pinSite h j).2
  have old : x∈(S.D i).old := List.mem_append_right _ (X.pin_site_original h j)
  have no : x∉(S.D i).newOrder := fun h=>(S.sound i).new_not_old h old
  change w*(if ((B.allocation paid).assigned h j).tip=y then anchorCharge S.D i x else 0)=
    if ((B.allocation paid).assigned h j).tip=y then w*(S.D i).linkDegree x else 0
  split <;> simp [anchorCharge,no]

theorem path_start_with_charge_cap {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r)) {q : List (List B.Copy)}
    (paid : PinSample.Joint B.stock q)
    (pair cap slack skel b : Nat) (r0 : X.bound.radius=r) (w0 : 0<w)
    (room : w*skel+loadMultiple b*v≤w*(cap+slack))
    (old : ∀ y,X.oldPaid (anchorCharge S.D) [y]≤skel)
    (chosen : ∀ y,PinSample.fibreSum ((B.fixedScores (S.pathLinkWeights X) y).map Prod.snd) q≤loadMultiple b*v) :
    (X.chargedAnchors (B.allocation paid) r pair cap).ShortReady X.hub r pair cap slack := by
  apply X.original_ready_start (B.allocation paid) pair cap slack r0
  intro y
  apply Nat.le_of_mul_le_mul_left _ w0
  rw [S.path_initial_charge_exact X B paid y]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (old y)) (chosen y)) room

end BHPT.AtomPrep.Parity.Program
