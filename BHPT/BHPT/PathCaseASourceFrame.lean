module
public import BHPT.PathCaseAColorSample
public import BHPT.TerminalNativeDegreeBank
public import BHPT.AtomStockChooseP
public import BHPT.AtomHubSurplusShore

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor Binary
variable {v g K n E : Nat} {F : Family g} {U : AtomDecomposition F K}
    (X : U.Scaffold v) {D H : Rat} {V : LoadProfile v}
    (J : RosterJointBook X.hub n E D H V) (C : PColorScale)

/-- The pre-protection P bank is built from the original scaffold,
the actual guarded roster, and the fixed heterogeneous source law. -/
structure PathSourceBank where
  bank : NativeBank v g
  named : bank.named (rosterHome X.hub)
  lines : bank.lines=(rosterPins X.hub (X.actualPinPool J.pin.exceptional X.bound.radius)).map RosterPin.line
  scale : bank.scale=inflationPair C.physicalKeep C.slotKeep C.ζ
  mass : ∀ t∈rosterPins X.hub (X.actualPinPool J.pin.exceptional X.bound.radius),
    bank.mass t.line=rosterBase J.pin.O t.hub t.tip

theorem path_source_bank_exists (order : v=2*n+1) (size : ∀ i,(F i).order≤n+1)
    (D0 : 0<D) (D1 : D≤1) (physical : 8*C.reserve≤D/2)
    (slots : 8*C.broad≤D/2) (ζ : 8*C.ζ≤D/2) :
    Nonempty (X.PathSourceBank J C) := by
  obtain ⟨B,names,_,lines,scale,mass⟩ :=
    actual_bank_from_joint_shore X.hubRun n order (X.guest_pin_budget size)
      D C.reserve C.broad C.ζ D0 D1 (Rat.le_of_lt C.reserve_range.1) physical C.r0 slots C.ζ0 ζ
      X.skeletonEdges X.occupied X.bound.radius E J.pin
  exact ⟨⟨B,names,lines,scale,mass⟩⟩

namespace PathSourceBank
variable {X J C} (B : X.PathSourceBank J C)

def offer (T : PColorTargets B.bank C) (t : Nat) (v0 : 0<v) (H0 : 0≤H)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins) : BulkHubOffer (T.bulkPaint t B.scale) X.hub where
  mask := X.actualPinPool J.pin.exceptional X.bound.radius
  profile := J.pin.O
  upper := H
  upper0 := H0
  order := v0
  active h m := by
    have z := low h m
    apply Classical.byContradiction
    intro f
    simp only [show h.pins=0 by omega,Nat.mul_zero] at z
    omega
  unique := X.hub_key_nd
  named := B.named
  lines := B.lines
  mass := B.mass
  limit h _ y _ := (J.pin.absolute h.site y).2

theorem path_source_bands (T : PColorTargets B.bank C) (t : Nat) (v0 : 0<v) (H0 : 0≤H)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins) (ζ0 : 0<C.ζ)
    (A j : Nat) (A0 : 0<A) (few : E≤admissionLimit X.bound.fixedDegree)
    (poly : let z := A*(v.log2.log2+1)^j
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧
      X.bound.cap+1≤2^z ∧ X.bound.radius≤z)
    (big : bulkGuardCutoff (5*(6*A)^2) (2*j) H C.ζ≤v)
    (bits : (Q:Rat)≤C.ζ/4*((2^t:Nat):Rat)) :
    ∀ h∈X.hub,Box ((h.pins:Rat)⁻¹*expectation (T.bulkPaint t B.scale).keepRate (allNativePorts v g)
      ((T.bulkPaint t B.scale).bank.forecast t (rosterHubTest h))-(1+C.ζ)) (C.ζ/2) := by
  let O := B.offer T t v0 H0 Q low
  intro h hm
  have margin := X.native_hub_guard_cutoff J few A j A0 poly C.ζ H0 ζ0 big h hm
  have round := Rat.natCast_le_natCast.mpr (low h hm)
  rw [Rat.natCast_mul] at round
  exact actual_hub_surplus_shore v0 B.bank X.hub X.skeletonEdges X.occupied J.pin.exceptional X.bound.radius
    J.pin.O h (O.active h hm) X.hub_key_nd hm B.lines B.mass H H0 (J.pin.absolute h.site)
    (J.pin.normalized h.site) t C.physicalKeep C.slotKeep C.ζ
    C.keeps.1 C.keeps.2.1 C.keeps.2.2.1 C.keeps.2.2.2 C.ζ0 B.scale margin
    (Rat.le_trans round (Rat.mul_le_mul_of_nonneg_right bits Rat.natCast_nonneg))

end PathSourceBank
end BHPT.AtomPrep.AtomDecomposition.Scaffold
