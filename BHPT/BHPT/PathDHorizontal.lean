module
public import BHPT.PathDVertical

@[expose] public section

/-! The horizontal panel contains physical adjacency reads plus at
most one random row read. Free and terminal masks at the same selected
index are complementary, not independent inputs. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

noncomputable def aimBit (L : SideLayout b) (G : Graph (hostOrder b)) (c : Role)
    (a : Site b) : Fin b→Bool :=
  beforeBit (j:=0) L G [] (fun _ => []) (aimed c a)

noncomputable def line (i : Fin j) (c : Role) (A : List (Site b)) : DPair.Probe b j :=
  ⟨fun x => prior D i (c,x) && condition (A.map (aimBit L G c)) x,[(i,demand c)]⟩

theorem line_good (i : Fin j) (c : Role) (A : List (Site b)) :
    (line D i c A).Good 1 := ⟨Nat.le_refl _,by simp [line]⟩

theorem graph_only (c : Role) (a : Site b) :
    beforeBit L G D.pending (freeWalls D) (aimed c a) = aimBit L G c a := by
  rcases a with ⟨s,x⟩
  cases c <;> cases s <;> rfl

theorem guest_aimed (i : Fin j) (c : Role) (x : Fin b) :
    beforeBit L G D.pending (freeWalls D) (guestWord i c) x =
    (prior D i (c,x) && (table D (i,x) == demand c)) := by
  rw [←originally D i (c,x)]
  cases c <;> rfl

theorem pure_count (c : Role) (A : List (Site b)) :
    beforeCount L G D.pending (freeWalls D) (A.map (aimed c)) =
      (List.finRange b).countP (condition (A.map (aimBit L G c))) := by
  simp only [beforeCount,List.map_map,Function.comp_def,graph_only]

theorem mixed_count (i : Fin j) (c : Role) (A : List (Site b)) :
    (line D i c A).count (DPair.across j b) (table D) =
      beforeCount L G D.pending (freeWalls D) (mixedWord i c A) := by
  unfold DPair.Probe.count beforeCount
  apply congrArg (fun p => (List.finRange b).countP p)
  funext x
  simp only [DPair.Probe.read,line,mixedWord,List.map_cons,List.map_map,
    Function.comp_def,graph_only,condition,List.all_cons,guest_aimed,DPair.across,
    List.all_nil,Bool.and_true]
  rw [Bool.and_right_comm]

end BHPT.PathCase.StageG.Arm
