module
public import BHPT.TerminalTailSameTape

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge
variable {v g c : Nat}

namespace TailProbe
variable (X : TailProbe v g c)
/- Extra final seat clipping changes a calibrated tail by at
most the number of extra clipped positions in its actual guest. -/
theorem extra_mask_debit (G : Graph v) (M N : Fin g×Fin v→Bool) (L : List (Fin v))
    (law : ∀ z,z∉L→N (X.guest,z)=M (X.guest,z)) :
    Box (X.seen G N-X.seen G M) (L.length:Rat) := by
  have a := X.correction G G M N L law
  have zero : (changedNeighbors G G X.host).length=0 := by
    classical simp [changedNeighbors]
  rw [zero] at a
  simpa only [Rat.natCast_ofNat,Rat.zero_add] using a

end TailProbe

namespace FrozenOrigins
variable {m : Nat} (A : FrozenOrigins m v g) (M : Rat)
variable (W : ∀ u y z,Box ((A.coeffs M).weight u y z) 1)

/- The exact terminal table can clip near guest/host pairs
without needing a mixed concentration statement there. -/
include W in
theorem clipped_tail_observation (P : TerminalRoster m v g) (same : P.guest=A.guest)
    (R : Graph v) (raw final : Fin g×Fin v→Bool) (near : Fin g→List (Fin v))
    (room : ∀ i z,z∉near i→final (i,z)=raw (i,z)) (ε : Rat)
    (mixed : ∀ u,Box (A.observedTest M P R raw (.tail u (P.image u))-
      A.idealTest M (.tail u (P.image u))) ε) :
    ∀ u,Box (A.observedTest M P R final (.tail u (P.image u))-
      A.idealTest M (.tail u (P.image u))) (ε+((near (P.guest u)).length:Rat)) := by
  intro u
  let y := P.image u
  let X := A.tailProbe M W u y
  have debit := X.extra_mask_debit R raw final (near (P.guest u))
    (fun z h=>by change final (A.guest u,z)=raw (A.guest u,z); rw [←same]; exact room _ z h)
  have e (N : Fin g×Fin v→Bool) : A.observedTest M P R N (.tail u y)=X.seen R N := by
    unfold observedTest TailProbe.seen FrozenTerminalCoefficients.tailObs
    change ((tailIndex R N y (P.guest u)).map ((A.coeffs M).weight u y)).sum=
      ((tailIndex R N y (A.guest u)).map ((A.coeffs M).weight u y)).sum
    rw [same]
  rw [←e raw,←e final] at debit
  have s := (mixed u).add debit
  have add (a b c : Rat) : a-b+(c-a)=c-b := by grind
  rwa [add] at s

end FrozenOrigins
end BHPT.TerminalMoments
