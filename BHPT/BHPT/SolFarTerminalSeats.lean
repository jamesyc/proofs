module
public import BHPT.TerminalTailSameTape

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge
variable {v g : Nat} (H : List (HubPlacement v g)) (r : Nat)

noncomputable def farTerminalSlots (raw : Fin g×Fin v→Bool) (p : Fin g×Fin v) : Bool := open Classical in
  raw p && decide (¬Within (hubIncidence (rosterHome H)) r (.inr p.1) (.inl p.2))

theorem far_terminal_seat (raw : Fin g×Fin v→Bool) (i : Fin g) (z : Fin v)
    (yes : farTerminalSlots H r raw (i,z)=true) :
    ¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inl z) := by
  classical
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2

theorem far_terminal_agree (raw : Fin g×Fin v→Bool) (i : Fin g) (z : Fin v)
    (far : ¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inl z)) :
    farTerminalSlots H r raw (i,z)=raw (i,z) := by
  classical
  change (raw (i,z) && decide (¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inl z)))=raw (i,z)
  rw [decide_eq_true far,Bool.and_true]

def ballGuests (z : Fin v) : List (Fin g) :=
  (walkBall (rosterIncidence H) r (.inl z)).filterMap (fun a => match a with
    | .inl _ => none
    | .inr i => some i)

theorem ball_guests_cover (i : Fin g) (z : Fin v)
    (near : Within (hubIncidence (rosterHome H)) r (.inr i) (.inl z)) : i∈ballGuests H r z := by
  have reverse := radius_reverse (hub_incidence_symm (rosterHome H)) near
  exact List.mem_filterMap.mpr ⟨.inr i,
    within_walk_ball (rosterIncidence H) (fun q=>roster_incidence_coverage H q) r (.inl z) (.inr i) reverse,rfl⟩

theorem ball_guests_card (D₀ : Nat) (deg : ∀ x,(rosterIncidence H x).length≤D₀) (z : Fin v) :
    (ballGuests H r z).length≤(D₀+1)^r :=
  Nat.le_trans (List.length_filterMap_le ..) (walk_ball_length (rosterIncidence H) D₀ deg r (.inl z))

theorem reserved_far_agree {F : Family g} (L : Leaf.Frames F v)
    (raw : Fin g×Fin v→Bool) (i : Fin g) (z : Fin v)
    (away : i∉ballGuests H r z) :
    Leaf.reservedSeats L (farTerminalSlots H r raw) (i,z)=Leaf.reservedSeats L raw (i,z) := by
  unfold Leaf.reservedSeats
  rw [far_terminal_agree H r raw i z (fun n=>away (ball_guests_cover H r i z n))]

theorem reserved_far_paid {F : Family g} (L : Leaf.Frames F v)
    (raw : Fin g×Fin v→Bool) (i : Fin g) (z : Fin v)
    (yes : Leaf.reservedSeats L (farTerminalSlots H r raw) (i,z)=true) :
    ¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inl z) :=
  far_terminal_seat H r raw i z (Bool.and_eq_true_iff.mp yes).1

def ProtectedSurvival.withFarSeats {F : Family g} (L : Leaf.Frames F v)
    (keep : NativePort v g→Bool) (raw : Fin g×Fin v→Bool)
    (S : ProtectedSurvival keep (Leaf.paidResidual L) (Leaf.reservedSeats L raw)) :
    ProtectedSurvival keep (Leaf.paidResidual L) (Leaf.reservedSeats L (farTerminalSlots H r raw)) where
  old := S.old
  masked i := S.masked i++ballHosts H r i
  edge := S.edge
  slot i z h fresh := by
    have o : z∉S.masked i := fun q=>fresh (List.mem_append_left _ q)
    have far : ¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inl z) := fun n=>
      fresh (List.mem_append_right _ (ball_hosts_cover H r i z n))
    unfold Leaf.reservedSeats at *
    rw [far_terminal_agree H r raw i z far]
    exact S.slot i z h o

theorem ProtectedSurvival.with_far_seats_card {F : Family g} (L : Leaf.Frames F v)
    (keep : NativePort v g→Bool) (raw : Fin g×Fin v→Bool)
    (S : ProtectedSurvival keep (Leaf.paidResidual L) (Leaf.reservedSeats L raw))
    (D₀ : Nat) (deg : ∀ x,(rosterIncidence H x).length≤D₀)
    (i : Fin g) :
    ((ProtectedSurvival.withFarSeats H r L keep raw S).masked i).length≤(S.masked i).length+(D₀+1)^r := by
  change (S.masked i++ballHosts H r i).length≤_
  rw [List.length_append]
  exact Nat.add_le_add_left (ball_hosts_card H r D₀ i deg) _

end BHPT.TerminalMoments
