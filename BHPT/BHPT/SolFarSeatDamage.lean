module
public import BHPT.SolFarTerminalSeats
public import BHPT.AtomDecompBAdamage

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge
variable {m v g : Nat} (H : List (HubPlacement v g)) (r : Nat)
    (P : TerminalRoster m v g) {F : Family g} (L : Leaf.Frames F v)
    (raw : Fin g×Fin v→Bool)

/-- Releasing only far seats can endanger J1 by at most one guest
per affected list entry, even if that guest had several requests. -/
theorem far_guest_count (t : EdgeTag v) :
    ((guestsAt P.queue (Leaf.reservedSeats L raw) t).length:Rat)≤
    ((guestsAt P.queue (Leaf.reservedSeats L (farTerminalSlots H r raw)) t).length:Rat)+
      ((ballGuests H r t.arc.2).length:Rat) := by
  have B := guest_change P t (Leaf.reservedSeats L raw)
    (Leaf.reservedSeats L (farTerminalSlots H r raw)) (ballGuests H r t.arc.2)
    (fun i out=>(reserved_far_agree H r L raw i t.arc.2 out).symm)
  have h := B.2
  grind

theorem far_tail_bound (X : FrozenTerminalCoefficients m v) (G : Graph v) (u : Fin m) (y : Fin v)
    (cap : ∀ z,Box (X.weight u y z) 1) :
    Box (X.tailObs P G (Leaf.reservedSeats L (farTerminalSlots H r raw)) u y-
      X.tailObs P G (Leaf.reservedSeats L raw) u y)
      ((ballHosts H r (P.guest u)).length:Rat) := by
  classical
  let W := List.finRange v
  let i := P.guest u
  let lost := ballHosts H r i
  let a := fun z=>decide (G.Adj y z ∧ Leaf.reservedSeats L (farTerminalSlots H r raw) (i,z)=true)
  let b := fun z=>decide (G.Adj y z ∧ Leaf.reservedSeats L raw (i,z)=true)
  change Box (((W.filter a).map (X.weight u y)).sum-((W.filter b).map (X.weight u y)).sum) _
  rw [sum_filter_as_ite W a (X.weight u y), sum_filter_as_ite W b (X.weight u y),←rat_sum_map_sub]
  let bad (z : Fin v) := decide (z∈lost)
  have row (z : Fin v) (_ : z∈W) :
      Box ((if a z then X.weight u y z else 0)-(if b z then X.weight u y z else 0))
        (if bad z then 1 else 0) := by
    by_cases hit : z∈lost
    · have p := cap z
      cases u : a z <;> cases w : b z <;> simp only [bad,hit,ite_true,ite_false,decide_true,Bool.false_eq_true]
      all_goals exact ⟨by have h:=p.1;have j:=p.2;grind,by have h:=p.1;have j:=p.2;grind⟩
    · have far : ¬Within (hubIncidence (rosterHome H)) r (.inr i) (.inl z) :=
        fun n=>hit (ball_hosts_cover H r i z n)
      have same : a z=b z := by
        unfold a b Leaf.reservedSeats
        rw [far_terminal_agree H r raw i z far]
      simp only [same,Rat.sub_self,bad,hit,decide_false,Bool.false_eq_true,ite_false]
      exact ⟨by decide,Rat.le_refl⟩
  have out := sum_box W _ _ row
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one] at out
  have q := List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter bad) (l₂:=lost)
    (fun z m=>of_decide_eq_true (List.mem_filter.mp m).2)
  exact out.weaken (Rat.natCast_le_natCast.mpr q)

end BHPT.TerminalMoments
