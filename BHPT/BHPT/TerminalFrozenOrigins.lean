module
public import BHPT.TerminalBoard

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g m : Nat}

/-- The paper's ideal arrays with the terminal parent's identity,
guest, and entire ideal row frozen before its host image is chosen. -/
structure FrozenOrigins (m v g : Nat) where
  guest : Fin m→Fin g
  parent : Fin m→Fin v→Rat
  joint : Fin m→Directed v→Rat
  physical : Directed v→Rat
  mask : Fin g→Fin v→Rat
  far : Directed v→Bool

noncomputable def TerminalRoster.decode (P : TerminalRoster m v g) (q : Request v g) : Option (Fin m) := by
  classical
  exact if h : ∃ u,P.request u=q then some (Classical.choose h) else none

theorem TerminalRoster.decode_own (P : TerminalRoster m v g) (u : Fin m) :
    P.decode (P.request u)=some u := by
  classical
  unfold TerminalRoster.decode
  let ex : ∃ a,P.request a=P.request u := ⟨u,rfl⟩
  rw [dite_eq_left ex]
  have eq := Classical.choose_spec ex
  exact congrArg some (P.no_repeat (congrArg Prod.fst eq) (congrArg Prod.snd eq))

noncomputable def FrozenOrigins.realized (A : FrozenOrigins m v g) (P : TerminalRoster m v g) :
    TerminalDensities v g where
  far := A.far
  joint q e := (P.decode q).elim 0 (fun p => A.joint p e)
  parent q y := (P.decode q).elim 0 (fun p => A.parent p y)
  physical := A.physical
  mask := A.mask

def FrozenOrigins.coeffs (A : FrozenOrigins m v g) (M : Rat) : FrozenTerminalCoefficients m v where
  weight u y z := M⁻¹*(A.joint u (y,z)/(A.parent u y*A.physical (y,z)*A.mask (A.guest u) z))

theorem FrozenOrigins.coeff_compat (A : FrozenOrigins m v g) (P : TerminalRoster m v g)
    (same : P.guest=A.guest) (M : Rat) (u : Fin m) (y z : Fin v) :
    (A.coeffs M).weight u y z=coeffDirection (A.realized P) M y z (P.request u) := by
  unfold FrozenOrigins.coeffs coeffDirection TerminalDensities.coefficient FrozenOrigins.realized
  dsimp only
  rw [P.decode_own]
  change _ = M⁻¹*(A.joint u (y,z)/(A.parent u y*A.physical (y,z)*A.mask (P.guest u) z))
  rw [same]

def FrozenOrigins.tailIdeal (A : FrozenOrigins m v g) (M : Rat) (u : Fin m) (y : Fin v) : Rat :=
  ((List.finRange v).map (fun z => A.physical (y,z)*A.mask (A.guest u) z*(A.coeffs M).weight u y z)).sum

def FrozenOrigins.dirIdeal (A : FrozenOrigins m v g) (M : Rat) (y z : Fin v) : Rat :=
  ((List.finRange m).map (fun u => A.parent u y*A.mask (A.guest u) z*(A.coeffs M).weight u y z/(v:Rat))).sum

def FrozenOrigins.slotIdeal (A : FrozenOrigins m v g) (M : Rat) (i : Fin g) (z : Fin v) : Rat :=
  (((List.finRange m).filter (fun u => decide (A.guest u=i))).map
    (fun u => ((List.finRange v).map (fun y => A.parent u y*A.physical (y,z)*(A.coeffs M).weight u y z/(v:Rat))).sum)).sum

/-- Finite index list for all three families of (I), containing even
potential host labels that the eventual embedding never chooses. -/
inductive IAddress (m v g : Nat)
  | tail (u : Fin m) (y : Fin v)
  | direction (y z : Fin v)
  | slot (i : Fin g) (z : Fin v)

def iAddresses (m v g : Nat) : List (IAddress m v g) :=
  ((List.finRange m).flatMap (fun u => (List.finRange v).map (IAddress.tail u)))++
  (((List.finRange v).flatMap (fun y => (List.finRange v).map (IAddress.direction y)))++
   ((List.finRange g).flatMap (fun i => (List.finRange v).map (IAddress.slot i))))

theorem iAddresses_mem (q : IAddress m v g) : q∈iAddresses m v g := by
  cases q with
  | tail u y =>
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨u,List.mem_finRange _,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩)
  | direction y z =>
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩⟩))
  | slot i z =>
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩⟩))

def FrozenOrigins.idealTest (A : FrozenOrigins m v g) (M : Rat) : IAddress m v g→Rat
  | .tail u y => A.tailIdeal M u y
  | .direction y z => A.dirIdeal M y z
  | .slot i z => A.slotIdeal M i z

noncomputable def FrozenOrigins.observedTest (A : FrozenOrigins m v g) (M : Rat)
    (P : TerminalRoster m v g) (R : Graph v) (allow : Fin g×Fin v→Bool) : IAddress m v g→Rat
  | .tail u y => (A.coeffs M).tailObs P R allow u y
  | .direction y z => (A.coeffs M).dirObs P allow y z
  | .slot i z => (A.coeffs M).slotObs P R i z

theorem FrozenOrigins.to_frozen_table (A : FrozenOrigins m v g) (P : TerminalRoster m v g)
    (same : P.guest=A.guest) (M ε : Rat) (R : Graph v) (allow : Fin g×Fin v→Bool)
    (estimate : ∀ t∈iAddresses m v g,
      Box (A.observedTest M P R allow t-A.idealTest M t) (ε*(v:Rat))) :
    TerminalITable R P.queue allow (A.realized P) M ε := by
  apply FrozenTerminalIProof.to_table (A.coeffs M)
  constructor
  · exact A.coeff_compat P same M
  · intro u y
    have h := estimate (.tail u y) (iAddresses_mem _)
    simpa only [FrozenOrigins.observedTest,FrozenOrigins.idealTest,FrozenOrigins.tailIdeal,
      FrozenTerminalCoefficients.tailRef,FrozenOrigins.realized,same] using h
  · intro y z _
    have h := estimate (.direction y z) (iAddresses_mem _)
    simpa only [FrozenOrigins.observedTest,FrozenOrigins.idealTest,FrozenOrigins.dirIdeal,
      FrozenTerminalCoefficients.dirRef,FrozenOrigins.realized,P.decode_own,Option.elim,same] using h
  · intro i z _
    have h := estimate (.slot i z) (iAddresses_mem _)
    simpa only [FrozenOrigins.observedTest,FrozenOrigins.idealTest,FrozenOrigins.slotIdeal,
      FrozenTerminalCoefficients.slotRef,FrozenOrigins.realized,P.decode_own,Option.elim,same] using h

end BHPT.TerminalMoments
