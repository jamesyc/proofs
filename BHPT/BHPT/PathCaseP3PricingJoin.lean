module
public import BHPT.PathCaseP3Price

@[expose] public section

/-! A normalized P3 matching watch is compared to the actual late
paint score on the same board, using the audited deletion and role
error only. This closes the old "predicted" interface without
guessing the marked fractional matching mean. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
    BHPT.TerminalMoments
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion}
    (B : BulkBoard R v c) (M : B.Changes)

theorem matching_watch_from_paint (v0 : 0<v) (live : B.Current M)
    (loose : ∀ a,(B.cell a).Loose (M a))
    (L : List (Fin g×Fin v)) (nd : L.Nodup)
    (key : (Fin g×Fin v)→Name v g)
    (inj : ∀ a b : Fin L.length,key (L.get a)=key (L.get b)→a=b)
    (inc : ∀ a,key a=.inr a.1 ∨ key a=.inl a.2)
    (marks : (Fin g×Fin v)→List (RawAddress v g×Bool))
    (d : Nat) (ω : Address v g→Bool) (w : PlanAddress (bulkPlanSize B.paint (realKeep ω))→Bool)
    (status : B.status=fun z=>B.paint.bank.portState B.paint.rounds d (realKeep ω) z w)
    (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ a∈L,Box ((B.markedNominal M a.1/(v:Rat))/
      B.paint.density (guestSlotPort a.1 a.2,B.ink.ordinarySlot)) cap) :
    let color (a : Fin g×Fin v) := BulkWire.color (guestSlotPort a.1 a.2) B.ink.ordinarySlot
    let touch (a : Fin g×Fin v) : key a=(color a).pair.1 ∨ key a=(color a).pair.2 := by
      unfold color BulkWire.pair BulkWire.atPort
      rw [guest_slot_literal]
      exact inc a
    let X := P3Read.one L key inj color touch (fun a=>(B.markedNominal M a.1/(v:Rat))/
      B.paint.density (guestSlotPort a.1 a.2,B.ink.ordinarySlot)) cap cap0 bound marks
    let f i y := indicator (takes (marks (i,y)) (raw ω))
    let A := B.policyAt M false
    let watch := slotWatch L nd (B.tagged M) f
    let late := scoreOf (X.late B.paint d ω w) B.tape
    let err (z : Fin g×Fin v) := roleError K B.amp B.floor B.δ B.error B.ε B.μ*B.markedNominal M z.1 +
      (slotFactor B.paint B.status B.tape B.ink.ordinarySlot z.1 z.2).abs*B.markedOmitted M z.1 z.2
    Box (watch.mean (A.live B.status B.tape) (A.normalized B.status B.tape)-late)
      ((v:Rat)⁻¹*(L.map fun z=>(f z.1 z.2).abs*err z).sum) := by
  dsimp only
  let f i y := indicator (takes (marks (i,y)) (raw ω))
  let c (a : Fin g×Fin v) := slotFactor B.paint B.status B.tape B.ink.ordinarySlot a.1 a.2
  let A := B.policyAt M false
  let obs := (slotWatch L nd (B.tagged M) f).mean (A.live B.status B.tape) (A.normalized B.status B.tape)
  have hp := P3Read.one_normal_price L id B.paint B.ink.ordinarySlot
    (fun a=>B.markedNominal M a.1/(v:Rat)) key inj inc cap cap0 bound marks d ω w B.tape
  dsimp only [id] at hp
  rw [←status] at hp
  rw [hp]
  have nv := Rat.ne_of_gt (Rat.natCast_pos.mpr v0)
  have e : (L.map fun a=>f a.1 a.2*c a*(B.markedNominal M a.1/(v:Rat))).sum=
      (v:Rat)⁻¹*(L.map fun a=>f a.1 a.2*c a*B.markedNominal M a.1).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simp only [Rat.div_def]
    grind
  change Box (obs-(L.map fun a=>f a.1 a.2*c a*(B.markedNominal M a.1/(v:Rat))).sum) _
  rw [e]
  have old := B.weighted_marked_mean M live loose L nd f
  dsimp only at old
  have pos := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have new := (show Box ((v:Rat)⁻¹) ((v:Rat)⁻¹) from ⟨by grind,Rat.le_refl⟩).mul old
  change Box ((v:Rat)⁻¹*((v:Rat)*obs-(L.map fun a=>f a.1 a.2*c a*B.markedNominal M a.1).sum)) _ at new
  rw [show ∀ a b c : Rat,a*(b-c)=a*b-a*c by intros;grind,←Rat.mul_assoc,
    Rat.inv_mul_cancel _ nv,Rat.one_mul] at new
  exact new

end BHPT.PathCase.RawThin
