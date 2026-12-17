module
public import BHPT.AtomDecompAQplan

@[expose] public section

/-! Distinguish the common terminal target from the thinner
actually painted subchannel. The former is used to evaluate
the endgame test, not silently set equal to the latter. -/
namespace BHPT.AtomPrep.PinMerge.TipPlan
open Coins Nibble Binary TerminalMoments PinColor
variable {m v g : Nat} {B : NativeBank v g} {C : SColorScale}
    (L : TipPlan m v g) (P : TerminalRoster m v g)
    (T : SColorTargets B C) (far : Directed v→Bool)

def density (T : SColorTargets B C) (e : Directed v) := C.leaf*T.ideal e.1 e.2

def gate (T : SColorTargets B C) (i : Fin g) (z : Fin v) := T.terminal i z+C.κ/20

def pre : FrozenOrigins m v g where
  guest := L.guest
  parent u := (L.law u).first
  joint u := (L.law u).joint
  physical := density T
  mask := gate T
  far := far

noncomputable def posted : TerminalDensities v g where
  parent q := (L.recover P q).first
  joint q := (L.recover P q).joint
  physical := density T
  mask := gate T
  far := far

theorem fetch (u) :
    (L.posted P T far).joint (P.request u)=(L.law u).joint ∧
    (L.posted P T far).parent (P.request u)=(L.law u).first := by
  simp only [posted,L.original,and_self]

theorem fetch_coeff (same : P.guest=L.guest) (M : Rat) (u : Fin m) (y z : Fin v) :
    ((L.pre T far).coeffs M).weight u y z=coeffDirection (L.posted P T far) M y z (P.request u) := by
  simp only [FrozenOrigins.coeffs,pre,coeffDirection,TerminalDensities.coefficient,posted,
    L.original]
  change _=M⁻¹*((L.law u).joint (y,z)/((L.law u).first y*density T (y,z)*gate T (P.guest u) z))
  rw [same]

theorem frozen_table (same : P.guest=L.guest) (M ε : Rat)
    (R : Graph v) (allow : Fin g×Fin v→Bool)
    (estimate : ∀ t∈iAddresses m v g,Box
      ((L.pre T far).observedTest M P R allow t-(L.pre T far).idealTest M t) (ε*(v:Rat))) :
    TerminalITable R P.queue allow (L.posted P T far) M ε := by
  apply FrozenTerminalIProof.to_table ((L.pre T far).coeffs M)
  constructor
  · exact L.fetch_coeff P T far same M
  · intro u y
    have h := estimate (.tail u y) (iAddresses_mem _)
    simpa only [FrozenOrigins.observedTest,FrozenOrigins.idealTest,FrozenOrigins.tailIdeal,
      FrozenTerminalCoefficients.tailRef,pre,posted,same] using h
  · intro y z _
    have h := estimate (.direction y z) (iAddresses_mem _)
    simpa only [FrozenOrigins.observedTest,FrozenOrigins.idealTest,FrozenOrigins.dirIdeal,
      FrozenTerminalCoefficients.dirRef,pre,posted,L.original,same] using h
  · intro i z _
    have h := estimate (.slot i z) (iAddresses_mem _)
    have r : ((L.pre T far).coeffs M).slotRef P (L.posted P T far) i z =
        (L.pre T far).slotIdeal M i z := by
      unfold FrozenTerminalCoefficients.slotRef FrozenOrigins.slotIdeal
      rw [show P.guest=(L.pre T far).guest from same]
      apply congrArg List.sum
      apply List.map_congr_left
      intro u _
      rw [(L.fetch P T far u).2]
      rfl
    rw [r]
    exact h

end BHPT.AtomPrep.PinMerge.TipPlan
