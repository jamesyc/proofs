module
public import BHPT.PathCaseBTilt
public import BHPT.PathCaseAP3Bridge

@[expose] public section

/-! Compose actual common draw, genuine parity bills and original
rate tilt to get the final B.v bounds. The only leftover price is a
deterministic scalar inequality in rates and charged finite edits. -/
namespace BHPT.PathCase.RawThin.P3Outer
open BHPT.SmallCore BHPT.Coins BHPT.Nibble BHPT.AtomPrep BHPT.AtomPrep.PinMerge
variable {v g c : Nat}
  {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}

theorem B_relative_rows {L' : LeafRoster v g} {H : Graph v} {pnd : List (Fin v×Fin v)} {PC f : Nat}
    (R : LeafRoster.BReceipt (L:=L') (H:=H) pnd PC f)
    (h : P3Outer L excluded Q P X δ p ρ s k) (v0 : 0<v) (r u GC : Nat)
    (ea : ∀ x,edits (List.finRange v) (AdjBit (rawGraph (raw h.tape)) x) (AdjBit H x)≤r)
    (sa : ∀ i,edits (List.finRange v) (rawAllowed (raw h.tape) i) (L'.allowed i)≤u)
    (gc : ∀ i,L'.guestCount i≤GC) (S : RawStar v g) (S0 : RawQuery.neighbors S∈Q)
    (p' : Rat) (s' : Fin g→Rat) (η γ : Rat)
    (p0 : 0≤p ∧ p≤1) (p1 : 0≤p' ∧ p'≤1) (s0 : ∀ i,0≤s i ∧ s i≤1) (s1 : ∀ i,0≤s' i ∧ s' i≤1)
    (pg : Box (p-p') η) (sg : ∀ i,Box (s i-s' i) η) :
    let target := p'^S.centers.length*(S.flags.map fun a => prescribedWeight (s' a.1) (some a.2)).prod
    let edits := S.centers.length*(r+(PC+f+1))+S.flags.length*(u+GC)
    let e := ((S.centers.length+S.flags.length:Nat):Rat)*η+(S.centers.length:Rat)*(v:Rat)⁻¹
    (e+δ)*(v:Rat)+(edits:Rat)≤2*γ*(target*(v:Rat)) →
      (1-2*γ)*(target*(v:Rat))≤(S.physicalCount R.residual R.free:Rat) ∧
      (S.physicalCount R.residual R.free:Rat)≤(1+2*γ)*(target*(v:Rat)) := by
  intro target ed e price
  exact bond_relative v _ ed (S.forecast p s) target δ e γ
    (S.tilt_to_nominal p p' s s' η v0 p0 p1 s0 s1 pg sg)
    (B_rows_trimmed R h v0 r u GC ea sa gc S S0) price

end BHPT.PathCase.RawThin.P3Outer
