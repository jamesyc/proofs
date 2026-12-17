module
public import BHPT.PathProgramEndpointRows
public import BHPT.PathCPanelEdits
public import BHPT.PathChestProbePanelTarget

@[expose] public section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine RawThin
variable {b g : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)} {C : Plans B}
  (E : Exterior C b)
local notation "v" => (hostOrder b)
variable (mark : Fin g→Fin (hostOrder b)→Bool)

theorem transported_endpoint_row (i : Fin g) (x : Fin v) (H : Graph v) {r : Nat} {p ξ : Rat}
    (paid : Box (((List.finRange v).countP (fun y=>mark i y && AdjBit H x y):Rat)-p) ξ)
    (matchTip : ∀ y,mark i y=true↔i∈OddActual.anchored E y)
    (change : edits (List.finRange v) (AdjBit H x) (AdjBit E.residual x)≤r) :
    Near (((allRowEnds E i).countP (AdjBit E.residual x)):Rat) p ((r:Rat)+ξ) := by
  have h := both (List.finRange v) (mark i) (mark i) (AdjBit H x) (AdjBit E.residual x)
  have eq : edits (List.finRange v) (mark i) (mark i)=0 := by simp [edits]
  rw [eq,Nat.zero_add] at h
  have f := CPanel.cost (List.finRange v) (fun y=>mark i y && AdjBit H x y)
    (fun y=>mark i y && AdjBit E.residual x y) (Nat.le_trans h change)
  rw [mark_row_ends_count E i _ matchTip] at f
  exact f.combine (box_near paid)

private theorem all_mask_debit {J : List (Fin g)} {ω : RawAddress v g→Bool}
    {free : Fin g→Fin v→Bool} {r : Nat} (Z : List (Fin v))
    (cost : ∀ z∈Z,edits J (fun i=>rawAllowed ω i z) (fun i=>free i z)≤r) :
    edits J (fun i=>Z.all (rawAllowed ω i)) (fun i=>Z.all (free i))≤Z.length*r := by
  induction Z with
  | nil => simp [edits]
  | cons z Z ih =>
    simp only [List.all_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm (Z.length*r) r]
    exact Nat.le_trans (both _ _ _ _ _)
      (Nat.add_le_add (cost z (List.mem_cons_self ..))
        (ih (fun x hx=>cost x (List.mem_cons_of_mem z hx))))

theorem transported_endpoint_column (J : List (Fin g)) (x : Fin v) (Z : List (Fin v))
    (ω : RawAddress v g→Bool) (free : Fin g→Fin v→Bool) {r : Nat} {p ξ : Rat}
    (paid : Box ((J.countP (fun i=>mark i x && Z.all (rawAllowed ω i)):Rat)-p) ξ)
    (matchTip : ∀ i,mark i x=true↔i∈OddActual.anchored E x)
    (change : ∀ z∈Z,edits J (fun i=>rawAllowed ω i z) (fun i=>free i z)≤r) :
    Near ((J.countP (fun i=>decide (i∈OddActual.anchored E x) && Z.all (free i))):Rat)
      p (((Z.length*r:Nat):Rat)+ξ) := by
  have h := both J (fun i=>mark i x) (fun i=>mark i x) (fun i=>Z.all (rawAllowed ω i))
    (fun i=>Z.all (free i))
  have eq : edits J (fun i=>mark i x) (fun i=>mark i x)=0 := by simp [edits]
  rw [eq,Nat.zero_add] at h
  have f := CPanel.cost J (fun i=>mark i x && Z.all (rawAllowed ω i))
    (fun i=>mark i x && Z.all (free i)) (Nat.le_trans h (all_mask_debit Z change))
  have mask : (fun i=>mark i x)=(fun i=>decide (i∈OddActual.anchored E x)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact matchTip i
  have g : (J.countP (fun i=>mark i x && Z.all (free i))) =
      J.countP (fun i=>decide (i∈OddActual.anchored E x) && Z.all (free i)) :=
    congrArg (fun z=>J.countP (fun i=>z i && Z.all (free i))) mask
  rw [g] at f
  exact f.combine (box_near paid)

end BHPT.PathCase.StageG.CPanel
