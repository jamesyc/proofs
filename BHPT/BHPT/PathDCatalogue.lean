module
public import BHPT.PathDPhysical

@[expose] public section

/-! Explicit exhaustive polynomial catalogue. Its contents are measurable
before the selection: the only row-dependent inputs are the original
vacancies and the old endpoints. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

def shortPanels (b : Nat) := ShortWords.words (symbols b) 7
def pairs (b : Nat) := ShortWords.words (List.finRange (hostOrder b)) 2

noncomputable def acrossTests (i : Fin j) :=
  ((shortPanels b).flatMap fun A => [line D i .x A,line D i .y A,line D i .z A]) ++
  ((pairs b).flatMap fun A => [poolLine D i false A,poolLine D i true A]) ++
  ((List.finRange (hostOrder b)).flatMap fun x =>
    [pickedLine L G i false x,pickedLine L G i true x])

noncomputable def catalogue : Deck j b where
  rows := (List.finRange j).flatMap (acrossTests D)
  cols := (rowLists b).map (vertical D) ++ ((List.finRange (hostOrder b)).flatMap fun x =>
    (List.finRange b).flatMap fun y => [oldCross D x false y,oldCross D x true y])

theorem in_line (i : Fin j) (c : Role) {A : List (Site b)} (h : A.length≤7) :
    line D i c A∈(catalogue D).rows := by
  have p : A∈shortPanels b :=
    (ShortWords.mem_words _ _ _).mpr ⟨h,fun x _ => symbol_in x⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨A,p,by cases c <;> simp⟩))⟩

theorem in_pool (i : Fin j) (s : Bool) {A : List V} (h : A.length≤2) :
    poolLine D i s A∈(catalogue D).rows := by
  have a : A∈pairs b :=
    (ShortWords.mem_words _ _ _).mpr ⟨h,fun _ _ => List.mem_finRange _⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨A,a,by cases s <;> simp⟩))⟩

theorem in_picked (i : Fin j) (s : Bool) (x : V) :
    pickedLine L G i s x∈(catalogue D).rows := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,by cases s <;> simp⟩)⟩

theorem in_vertical {W : List (Site b)} (h : SignedWord W) :
    vertical D W∈(catalogue D).cols :=
  List.mem_append_left _ (List.mem_map.mpr ⟨W,rowList_iff.mpr h,rfl⟩)

theorem in_old (x : V) (s : Bool) (y : Fin b) :
    oldCross D x s y∈(catalogue D).cols :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,
    List.mem_flatMap.mpr ⟨y,List.mem_finRange _,by cases s <;> simp⟩⟩)

def rowsCap (j b : Nat) :=
  j*((b*3+1)^7*3+(hostOrder b+1)^2*2+hostOrder b*2)
def colsCap (b : Nat) := (b*3+1)^4+hostOrder b*(b*2)

theorem finite_catalogue :
    (catalogue D).rows.length≤rowsCap j b ∧ (catalogue D).cols.length≤colsCap b := by
  have sy : (symbols b).length=b*3 := by
    rw [symbols,ShortWords.flat_length _ _ 3 (fun _ _ => rfl),List.length_finRange]
  have lineSize : (shortPanels b).length ≤ (b*3+1)^7 := by
    simpa only [shortPanels,sy] using ShortWords.cardinal (symbols b) 7
  have aSize : (pairs b).length ≤ (hostOrder b+1)^2 := by
    simpa only [pairs,List.length_finRange] using ShortWords.cardinal (List.finRange (hostOrder b)) 2
  have length (i : Fin j) : (acrossTests D i).length =
      (shortPanels b).length*3+(pairs b).length*2+hostOrder b*2 := by
    rw [acrossTests,List.length_append,List.length_append,
      ShortWords.flat_length _ _ 3 (fun _ _ => rfl),
      ShortWords.flat_length _ _ 2 (fun _ _ => rfl),
      ShortWords.flat_length _ _ 2 (fun _ _ => rfl),List.length_finRange]
  constructor
  · simp only [catalogue,ShortWords.flat_length _ _ _ (fun i _ => length i),
      List.length_finRange,rowsCap]
    exact Nat.mul_le_mul_left _ (by omega)
  · have cols : (rowLists b).length≤(b*3+1)^4 := by
      rw [rowLists]
      exact Nat.le_trans (List.length_filter_le _ _) (by
        simpa only [sy] using ShortWords.cardinal (symbols b) 4)
    change ((_ ++ _):List (DPair.Probe j b)).length≤_
    rw [List.length_append,List.length_map,ShortWords.flat_length _ _ (b*2) (fun x _ => by
      rw [ShortWords.flat_length _ _ 2 (fun _ _ => rfl),List.length_finRange]),List.length_finRange]
    exact Nat.add_le_add_right cols _

end BHPT.PathCase.StageG.Arm
