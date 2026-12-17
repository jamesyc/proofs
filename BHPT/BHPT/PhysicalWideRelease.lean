module
public import BHPT.PhysicalWidePin

@[expose] public section

/-! Pay the entire one-hop source test on any linear-width mask.
Guests can pick that mask after seeing the completed trajectory;
neither the slot alarms nor the fixed-fibre concentration is rerun. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState PinMerge PinColor Coins Nibble SmallMenu AtomDecomposition
variable {v k e g K w l Q : Nat} {F : Family g}
    (S : Stage F K w l v) (C : S.Crops) (X : S.uncut.Scaffold v)
    {Z : List (Fin v)} {r : Nat} (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (few : g≤2*v) (v0 : 0<v) {L : Fin g→Nat}
    (cost : S.uncut.Costed w v L) (fit : ∀ i,(F i).order≤v)


variable (drift : ∀ y,B.fixedDrift (X.pinRow (S.uncut.tariff [Hop.both])) y≤(Q:Rat)*(v:Rat))
    (mesh : 4*k*Q≤blockSize v e)
    (cap : ∀ y,X.oldPaid (S.uncut.tariff [Hop.both]) [y]≤2329*v)
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (pin : ∀ a∈X.widePinAlarms B v0 (modest_short cost X.valid.no_hub fit [Hop.both] (by decide)) drift mesh,a.signal q=false)

include cap pin in
theorem wide_start {pair load : Nat} (Y : List (Fin v)) (h : Y∈hosts v k) :
    (S.freshStart C X (B.allocation paid) pair load).cur.measuredWeight (S.uncut.tariff [Hop.both]) Y≤
      k*(2329*v)+screenLimit v e := by
  have b := Nat.le_trans (X.wide_old cap Y) (Nat.mul_le_mul_right _ (small h))
  have t : ([Hop.both],Y)∈tests v k := tested.mpr ⟨by decide,h⟩
  have j := X.wide_pin_pass B v0 (modest_short cost X.valid.no_hub fit [Hop.both] (by decide)) drift mesh paid pin _ t
  have old := X.old_set (B.allocation paid) (show S.uncut.offHubs (S.uncut.tariff [Hop.both]) from ((modest_short cost X.valid.no_hub fit [Hop.both] (by decide))).none) Y
  rw [measuredWeight]
  apply Nat.le_trans _ (Nat.add_le_add b j)
  rw [←old]
  apply Nat.le_of_eq
  apply congrArg Series
  funext i
  rw [measuredRow,S.fresh_empty,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  rfl

def wideCost (v k e : Nat) := k*(2329*v)+screenLimit v e+screenLimit v e

set_option maxHeartbeats 2000000 in
include cap pin in
theorem wide_release {pair load c : Nat} {p : Rat} (p0 : 0≤p) (rate : (v:Rat)*p≤(c:Rat)) (mask : 4*2^e*k*c≤v)
    (run : NativeAnchorRun (S.sound C) p (S.freshStart C X (B.allocation paid) pair load) ((S.freshStart C X (B.allocation paid) pair load)).cur.todo)
    (dom : (S.result C).Recrop S.uncut)
    (bal : ((S.freshStart C X (B.allocation paid) pair load)).cur.todoBalance ((S.freshStart C X (B.allocation paid) pair load)).cur.todo)
    {Y : NativeAnchorState (S.result C) v (X.oldSlots (B.allocation paid))
      (X.oldEdges (B.allocation paid))} {tr : Trace v} (hit : run.Reaches Y tr)
    (second : ∀ a∈run.screenAlarms bal dom cost X.valid.no_hub fit few v0 p0 rate mask,
      a.fail Y tr=false) :
    ∀ J : List (Fin v),J.length≤k→
      S.uncut.mass (onSet (S.uncut.tariff [Hop.both]) Y.cur.label J)≤wideCost v k e := by
  intro J len
  let A := S.freshStart C X (B.allocation paid) pair load
  let R := (List.finRange v).filter (fun x=>decide (x∈J))
  have h : R∈hosts v k := include_filter _ (Nat.le_trans
    (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) (fun _ m=>
      of_decide_eq_true (List.mem_filter.mp m).2)) len)
  have t : ([Hop.both],R)∈tests v k := tested.mpr ⟨by decide,h⟩
  have a := second _ (List.mem_map.mpr ⟨⟨_,t⟩,List.mem_attach _ _,rfl⟩)
  have m : Y.cur.measuredWeight (S.uncut.tariff [Hop.both]) R < A.cur.measuredWeight (S.uncut.tariff [Hop.both]) R+screenLimit v e :=
    Nat.lt_of_not_ge (of_decide_eq_false a)
  have prev := S.wide_start C X B v0 cost fit drift mesh cap paid pin (pair:=pair) (load:=load) R h
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_of_lt m) (Nat.add_le_add_right prev _))
  apply Nat.le_of_eq
  unfold mass measuredWeight
  apply congrArg Series
  funext i
  rw [measuredRow,Y.cur.full_placed (hit.length_done run).2,dom.anchors]
  simp only [R,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  rfl

theorem wide_scaled (v k e : Nat) (h : Screen v k e) (c : k≤blockSize v e) :
    wideCost v k e*2^e≤2617*v*v := by
  have a : 7≤blockSize v e := by
    apply (Nat.le_div_iff_mul_le (show 0<2^e from Nat.pow_pos (by decide))).mpr
    exact Nat.le_trans (Nat.mul_le_mul (by decide : 7≤14)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) h.room
  have b : screenBase v e+screenBits v e≤3*blockSize v e := by
    unfold screenBase screenBits;omega
  have j := Nat.mul_le_mul_left (2329*v) c
  have p := Nat.mul_le_mul_left (48*v) b
  have bill : wideCost v k e≤2617*v*blockSize v e := by
    unfold wideCost screenLimit
    rw [Nat.mul_comm k (2329*v)]
    rw [Nat.mul_assoc 2329,Nat.mul_assoc 2329] at j
    rw [Nat.mul_assoc 48,Nat.mul_assoc 48,Nat.mul_left_comm v 3] at p
    rw [Nat.mul_assoc 2329,Nat.mul_assoc 48,Nat.mul_assoc 2617]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ bill)
  rw [Nat.mul_assoc (2617*v)]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end BHPT.AtomPrep.Decomp.Stage
