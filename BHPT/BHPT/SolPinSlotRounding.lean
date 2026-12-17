module
public import BHPT.SolPinSlotPaint
public import BHPT.SolSlotCatalogue

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (O : BulkHubOffer (T.colors.bulkPaint t scale protect) A.hub)

local notation "P" => T.colors.bulkPaint t scale protect
local notation "sc(" i "," z ")" => T.slotPinPaintColumn a i z tag D₀ deg O.unique a0 a1

noncomputable def pinnedSlotDensity (y z : Fin v) : Rat :=
  if ne : y≠z then (P).density (physicalPort (Edge.ofDistinct y z ne),1) else 0

theorem pinned_slot_density_unit (y z : Fin v) (p : Rat)
    (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1) :
    Box (T.pinnedSlotDensity t scale protect y z) 1 := by
  unfold pinnedSlotDensity
  split
  next ne =>
    let w : BulkWire v g 5 := .color (physicalPort (Edge.ofDistinct y z ne)) 1
    change Box (BulkWire.prediction P w) 1
    unfold BulkWire.prediction
    have h (x) (_ : x∈allNativePorts v g) := And.intro (Rat.le_of_lt p0) p1
    have prob (x) (mem : x∈allNativePorts v g) : 0≤(P).keepRate x ∧ (P).keepRate x≤1 := by
      rw [keep]
      exact h x mem
    have lo := exp_mono (P).keepRate (allNativePorts v g) prob (fun _=>0) (BulkWire.early P w).eval
      (fun a=>(BulkWire.early_unit P w a).1)
    have hi := exp_mono (P).keepRate (allNativePorts v g) prob (BulkWire.early P w).eval (fun _=>1)
      (fun a=>(BulkWire.early_unit P w a).2)
    rw [exp_const] at lo hi
    exact ⟨by grind,hi⟩
  · exact ⟨by decide,by decide⟩

noncomputable def guardedSlot (i : Fin g) (z : Fin v) : Rat :=
  ((slotPinPairs A i).map fun (h,y)=>T.slotPinAverage a i z h y*
    T.pinnedSlotDensity t scale protect y z*
    targetCredit O.mask (rosterBase O.profile) h.val y).sum

theorem slot_pin_rounding (i : Fin g) (z : Fin v) (p ζ : Rat)
    (keep : (P).keepRate=fun _=>p) (p0 : 0<p) (p1 : p≤1) (z0 : 0≤1+ζ)
    (bank : (P).bank.scale=inflation p ζ) :
    Box ((sc(i,z)).Estimate P-(v:Rat)⁻¹*((1+ζ)*T.guardedSlot t scale protect a O i z))
      (((slotPinHubs A i).length:Rat)*(1/((2^t:Nat):Rat))) := by
  let V := slotPinPairs A i
  let r := fun q : A.HostHub×Fin v=>T.slotPinAverage a i z q.1 q.2
  let s := fun q : A.HostHub×Fin v=>T.pinnedSlotDensity t scale protect q.2 z
  let f := fun q : A.HostHub×Fin v=>BulkWire.prediction P (BulkWinner.wire q.1.val q.2 tag)
  let g₀ := fun q : A.HostHub×Fin v=>targetCredit O.mask (rosterBase O.profile) q.1.val q.2
  let e := 1/((2^t:Nat):Rat)
  have estimate : (sc(i,z)).Estimate P=(v:Rat)⁻¹*(V.map fun q=>r q*s q*f q).sum := by
    unfold BulkColumn.Estimate
    rw [←rat_sum_map_scale]
    change (List.map _ (List.finRange V.length)).sum=(V.map _).sum
    rw [←bulk_map_fin V]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    let y := (V.get j).2
    let h := (V.get j).1
    change (if y≠z then (v:Rat)⁻¹*r (V.get j) else 0)*
      ((if ne : y≠z then [BulkWinner.wire h.val y tag,.color (physicalPort (Edge.ofDistinct y z ne)) (1:Fin 5)]
        else []).map (BulkWire.prediction P)).prod=(v:Rat)⁻¹*(r (V.get j)*s (V.get j)*f (V.get j))
    by_cases ne : y≠z
    · rw [ite_eq_left ne,dite_eq_left ne]
      change (v:Rat)⁻¹*r (V.get j)*(f (V.get j)*((P).density
        (physicalPort (Edge.ofDistinct y z ne),1)*1))=(v:Rat)⁻¹*(r (V.get j)*s (V.get j)*f (V.get j))
      have es : s (V.get j)=(P).density (physicalPort (Edge.ofDistinct y z ne),1) := dite_eq_left ne
      rw [es,Rat.mul_one]
      grind
    · rw [ite_eq_right ne,Rat.zero_mul]
      have es : s (V.get j)=0 := dite_eq_right ne
      rw [es,Rat.mul_zero,Rat.zero_mul,Rat.mul_zero]
  have row (q : A.HostHub×Fin v) (_ : q∈V) :
      Box (r q*s q*f q-(1+ζ)*(r q*s q*g₀ q)) e := by
    have l := (T.slot_pin_average_unit a i z a0 a1 q.1 q.2).mul
      (T.pinned_slot_density_unit t scale protect q.2 z p keep p0 p1)
    have m := l.mul (O.expected q.1.val q.1.property q.2 tag p ζ keep p0 p1 z0 bank)
    have eq : r q*s q*f q-(1+ζ)*(r q*s q*g₀ q)=r q*s q*(f q-(1+ζ)*g₀ q) := by grind
    rw [eq]
    change Box (r q*s q*(f q-(1+ζ)*g₀ q)) ((1:Rat)*1*e) at m
    simpa only [Rat.one_mul] using m
  have all := sum_box V _ _ row
  rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_const] at all
  have iv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have measured := (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩).mul all
  have p : (v:Rat)⁻¹*((V.length:Rat)*e)=((slotPinHubs A i).length:Rat)*e := by
    have q := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
    rw [show V.length=(slotPinHubs A i).length*v from slot_pin_pairs_count A i,Rat.natCast_mul]
    grind
  rw [p] at measured
  rw [estimate]
  unfold guardedSlot
  change Box ((v:Rat)⁻¹*(V.map fun q=>r q*s q*f q).sum-
    (v:Rat)⁻¹*((1+ζ)*(V.map fun q=>r q*s q*g₀ q).sum)) _
  exact ⟨by have h := measured.1;grind,by have h := measured.2;grind⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
