module
public import BHPT.PathChestArmGate
public import BHPT.PathOrderDArmRows
public import BHPT.PathCaseDBoundary

@[expose] public section

/-! The exact charged D roster.  Slot and physical bands use the
same free rows and the same old/new anchors, regardless of how the
assignment permutes each row's selected indices. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

abbrev jobs (i : Fin (DBook.keys j q).length) : Piece G m 3 :=
  D.arm ((DBook.keys j q).get i)

theorem jobs_plain (a : Fin (DBook.keys j q).length) : Plain (jobs D a) :=
  fun _ _ => rfl

theorem arm_closed (a : DBook.Key j q) : Chain.sealedEnds (D.arm a) := by
  obtain ⟨⟨i,z⟩,s⟩ := a
  have old (r : Bool) : D.free i (D.old i z r)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have x := (D.free_before h).1
    rw [D.old_closed] at x
    contradiction
  have new (r : Bool) : D.free i (D.new i z r)=false :=
    Bool.eq_false_iff.mpr fun h => (D.free_before h).2.1 (D.new_blocked i z r)
  cases s
  · exact ⟨old false,new false⟩
  · exact ⟨new true,old true⟩

theorem jobs_sealed (a : Fin (DBook.keys j q).length) : Chain.sealedEnds (jobs D a) :=
  arm_closed D _

theorem real_bill (w d l h : Rat) (e : Edge (hostOrder b)) :
    Chain.roleBill (jobs D) w d l h e =
      ((List.finRange (DBook.keys j q).length).map fun a =>
        let k := (DBook.keys j q).get a
        let f := armCost G (D.free k.1.1) w d l h e.low e.high
        f (D.arm k).start + f (D.arm k).stop).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun a _ => arm_bill (jobs D a) (jobs_plain D a) w d l h e.low e.high

theorem slot_bill_roster (w d l h : Rat) (p : Fin m) (x : V) :
    Chain.slotBill (jobs D) w d l h p x =
      ((List.finRange (DBook.keys j q).length).map fun a =>
        let k := (DBook.keys j q).get a
        if D.guest k.1.1=p ∧ D.free k.1.1 x=true then
          bare w d l h + one w d l h*(tally (G.Adj x (D.arm k).start)+tally (G.Adj x (D.arm k).stop))
        else 0).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let A := jobs D a
  change ((List.finRange 3).map fun i =>
    if A.guest=p then Chain.slotQuote A i x w d l h else 0).sum =
    if A.guest=p ∧ A.free x=true then bare w d l h +
      one w d l h*(tally (G.Adj x A.start)+tally (G.Adj x A.stop)) else 0
  by_cases hp : A.guest=p
  · simp only [hp,ite_true,true_and]
    exact slot_bill A (jobs_plain D a) w d l h x
  simp [hp,rat_sum_const]

end BHPT.PathCase.StageG.Arm
