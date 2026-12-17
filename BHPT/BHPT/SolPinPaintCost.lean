module
public import BHPT.SolPinSlotIdeal
public import BHPT.TerminalPinMargin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkHubOffer
open Coins Nibble PinColor PinSample Binary TerminalMoments
variable {g v c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c} (O : BulkHubOffer P H)

theorem winner_allow (h : HubPlacement v g) (hm : h∈H) (y : Fin v) (tag : Fin c) :
    BulkWire.allow P (BulkWinner.wire h y tag)≤O.price*(h.pins:Rat) := by
  have p := Rat.natCast_pos.mpr (O.active h hm)
  have q := Rat.mul_le_mul_of_nonneg_right (O.one h hm y tag) (Rat.le_of_lt p)
  have e := Rat.inv_mul_cancel (h.pins:Rat) (Rat.ne_of_gt p)
  grind

end BHPT.AtomPrep.PinMerge.BulkHubOffer

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (P : BulkPaint v g 5) (O : BulkHubOffer P A.hub)

private theorem abs_scale_nn (x y : Rat) (x0 : 0≤x) : (x*y).abs=x*y.abs := by
  by_cases e : 0≤y
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg x0 e),Rat.abs_of_nonneg e]
  · have n : y≤0 := by grind
    have p : x*y≤0 := by
      have p := Rat.mul_le_mul_of_nonneg_left n x0
      rwa [Rat.mul_zero] at p
    rw [Rat.abs_of_nonpos p,Rat.abs_of_nonpos n]
    grind

private theorem two_read_price {P : BulkPaint v g 5} {O : BulkHubOffer P A.hub}
    (h : A.HostHub) (y : Fin v) (tag : Fin 5) (u : NativePort v g) (rate : Rat)
    (b : Box rate 1) :
    (v:Rat)⁻¹*rate.abs*2*((([BulkWinner.wire h.val y tag,.color u 1] :
      List (BulkWire v g 5)).map (BulkWire.allow P)).prod)≤
      (v:Rat)⁻¹*2*O.price*(h.val.pins:Rat) := by
  have inv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr O.order))
  have live := BulkWire.allow_nonneg P (BulkWinner.wire h.val y tag)
  have wide := O.winner_allow h.val h.property y tag
  have ab : rate.abs≤1 := by
    by_cases h : 0≤rate
    · rw [Rat.abs_of_nonneg h]; exact b.2
    · rw [Rat.abs_of_nonpos (by grind)]; have p := b.1; grind
  have l := Rat.mul_le_mul_of_nonneg_right ab live
  rw [Rat.one_mul] at l
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans l wide)
    (Rat.mul_nonneg inv (by decide : (0:Rat)≤2))
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  rw [show BulkWire.allow P (.color u 1)=1 from rfl,Rat.mul_one,Rat.mul_one]
  exact Rat.le_trans (by grind : _≤((v:Rat)⁻¹*2)*(rate.abs*BulkWire.allow P (BulkWinner.wire h.val y tag)))
    (Rat.le_trans t (by grind))

theorem direction_pin_paint_cost (y z : Fin v) (room : ∀ x,hostPinLoad A.hub x≤v) :
    (T.directionPinPaintColumn a tag D₀ deg O.unique a0 a1 y z).cost P≤2*P.bank.scale*O.upper := by
  let X := T.directionPinPaintColumn a tag D₀ deg O.unique a0 a1 y z
  have vp := Rat.natCast_pos.mpr J.v0
  have inv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  let rate := fun j : Fin A.hub.length=>T.directionPinAverage a y z ⟨A.hub.get j,List.get_mem _ j⟩
  let r := fun j : Fin A.hub.length=>(v:Rat)⁻¹*2*O.price*((A.hub.get j).pins:Rat)
  have line (j : Fin A.hub.length) (_ : j∈List.finRange A.hub.length) :
      (X.coeff j).abs*((X.wires j).length:Rat)*((X.wires j).map (BulkWire.allow P)).prod≤r j := by
    change ((v:Rat)⁻¹*rate j).abs*2*((([BulkWinner.wire (A.hub.get j) y tag,
      .color (guestSlotPort (A.hub.get j).guest z) 1] : List (BulkWire v g 5)).map (BulkWire.allow P)).prod)≤_
    rw [abs_scale_nn _ _ inv]
    exact two_read_price (O:=O) ⟨A.hub.get j,List.get_mem _ j⟩ _ _ _ _
      (T.direction_pin_average_unit a a0 a1 y z _)
  have pay := rat_sum_map_le (List.finRange A.hub.length) _ _ line
  change X.cost P≤_ at pay
  dsimp only [r] at pay
  rw [bulk_map_fin A.hub (fun h=>(v:Rat)⁻¹*2*O.price*(h.pins:Rat)),rat_sum_map_scale] at pay
  have tot : ((A.hub.map fun h=>(h.pins:Rat)).sum)≤(v:Rat)*(v:Rat) := by
    rw [show ((A.hub.map fun h=>(h.pins:Rat)).sum)=((A.hub.map HubPlacement.pins).sum:Rat) by
      rw [cast_sum_nat,List.map_map]; rfl,←host_load_total]
    have q := rat_sum_map_le (List.finRange v) (fun y=>(hostPinLoad A.hub y:Rat))
      (fun _=>(v:Rat)) (fun y _=>Rat.natCast_le_natCast.mpr (room y))
    rw [rat_sum_const,List.length_finRange] at q
    rwa [cast_sum_nat,List.map_map,Function.comp_def]
  have big := Rat.mul_le_mul_of_nonneg_left tot
    (Rat.mul_nonneg (Rat.mul_nonneg inv (by decide : (0:Rat)≤2)) O.price0)
  have eq : ((v:Rat)⁻¹*2*O.price)*((v:Rat)*(v:Rat))=2*P.bank.scale*O.upper := by
    have e := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vp)
    unfold BulkHubOffer.price
    change (v:Rat)⁻¹*2*(P.bank.scale*O.upper*(v:Rat)⁻¹)*((v:Rat)*(v:Rat))=_
    grind
  rw [eq] at big
  exact Rat.le_trans pay big

theorem slot_pin_paint_cost (i : Fin g) (z : Fin v) :
    (T.slotPinPaintColumn a i z tag D₀ deg O.unique a0 a1).cost P≤2*P.bank.scale*O.upper := by
  let X := T.slotPinPaintColumn a i z tag D₀ deg O.unique a0 a1
  let L := slotPinPairs A i
  have vp := Rat.natCast_pos.mpr J.v0
  have inv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  let r := fun k : Fin L.length=>(v:Rat)⁻¹*2*O.price*((L.get k).1.val.pins:Rat)
  have line (k : Fin L.length) (_ : k∈List.finRange L.length) :
      (X.coeff k).abs*((X.wires k).length:Rat)*((X.wires k).map (BulkWire.allow P)).prod≤r k := by
    let h := (L.get k).1
    let y := (L.get k).2
    change (if y≠z then (v:Rat)⁻¹*T.slotPinAverage a i z h y else 0).abs*
      ((if ne : y≠z then [BulkWinner.wire h.val y tag,.color (physicalPort (Edge.ofDistinct y z ne)) (1:Fin 5)]
        else []).length:Rat)*
      (((if ne : y≠z then [BulkWinner.wire h.val y tag,.color (physicalPort (Edge.ofDistinct y z ne)) (1:Fin 5)]
        else []).map (BulkWire.allow P)).prod)≤_
    by_cases ne : y≠z
    · rw [ite_eq_left ne,dite_eq_left ne,abs_scale_nn _ _ inv]
      exact two_read_price (O:=O) h _ _ _ _ (T.slot_pin_average_unit a i z a0 a1 h y)
    · rw [ite_eq_right ne,dite_eq_right ne]
      simp only [Rat.abs_zero,List.length_nil,Rat.natCast_ofNat,Rat.mul_zero,Rat.zero_mul]
      change 0≤_
      exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg inv (by decide : (0:Rat)≤2)) O.price0) Rat.natCast_nonneg
  have pay := rat_sum_map_le (List.finRange L.length) _ _ line
  change X.cost P≤_ at pay
  dsimp only [r] at pay
  rw [bulk_map_fin L (fun q=>(v:Rat)⁻¹*2*O.price*(q.1.val.pins:Rat)),rat_sum_map_scale] at pay
  have tot : (L.map fun q=>(q.1.val.pins:Rat)).sum≤(v:Rat)*(v:Rat) := by
    change (((slotPinHubs A i).flatMap fun h=>(List.finRange v).map (h,·)).map
      (fun q=>(q.1.val.pins:Rat))).sum≤_
    rw [bulk_sum_flat]
    simp only [List.map_map,Function.comp_def,rat_sum_const,List.length_finRange]
    rw [rat_sum_map_scale,slot_pin_hubs_load]
    have geom := A.seat_count J.sound J.same i
    have size := J.size i
    have ord := J.order
    have pin : guestPinLoad A.hub i≤v := by omega
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr pin) Rat.natCast_nonneg
  have big := Rat.mul_le_mul_of_nonneg_left tot
    (Rat.mul_nonneg (Rat.mul_nonneg inv (by decide : (0:Rat)≤2)) O.price0)
  have eq : ((v:Rat)⁻¹*2*O.price)*((v:Rat)*(v:Rat))=2*P.bank.scale*O.upper := by
    have e := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vp)
    unfold BulkHubOffer.price
    change (v:Rat)⁻¹*2*(P.bank.scale*O.upper*(v:Rat)⁻¹)*((v:Rat)*(v:Rat))=_
    grind
  rw [eq] at big
  exact Rat.le_trans pay big

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
