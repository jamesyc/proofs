module
public import BHPT.PathChestArmPack

@[expose] public section

/-! Derive the joint D free/free count at every actual physical edge
from the very same short row-word inventory already needed by F.
The missing perfect matching rules out the illegal repeated-column word. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)


def group (x y : V) := (List.finRange j).filter fun i => D.free i x && D.free i y

private def bankRole (s : Bool) : Role := if s then .y else .x

theorem named {x : V} (hx : x ≠ L.special) : ∃ s i,FStock.named L s i=x := by
  rcases L.exhaustive x with h|⟨i,h⟩|⟨i,h⟩
  · contradiction
  · exact ⟨false,i,h⟩
  · exact ⟨true,i,h⟩

theorem distinct {e : Edge (hostOrder b)} (live : Live L G) (he : e∈G.edges)
    {s t : Bool} {i k : Fin b} (first : FStock.named L s i=e.low)
    (second : FStock.named L t k=e.high) : i≠k := by
  rintro rfl
  cases s <;> cases t
  · exact e.low_ne_high (first.symm.trans second)
  · apply live.noMate i
    have a : L.left.toFun i=e.low := first
    have z : L.right.toFun i=e.high := second
    unfold SideLayout.arc
    simp only [a,z,Edge.canonical_low_high]
    exact he
  · apply live.noMate i
    have a : L.left.toFun i=e.high := second
    have z : L.right.toFun i=e.low := first
    unfold SideLayout.arc
    simp only [a,z,Edge.canonical_high_low]
    exact he
  · exact e.low_ne_high (first.symm.trans second)

private theorem read_free (s : Bool) (i : Fin b) (p : Fin j) :
    rowTerm L D.pending (freeWalls D) p (bankRole s,i) = D.free p (FStock.named L s i) := by
  cases s <;> simp [rowTerm,bankRole,vacant,freeWalls]

theorem joint_free (live : Live L G) {before : Role→Rat} {f r : Rat}
    (x0 : before .x=f) (y0 : before .y=f)
    (rows : actualRows L D.pending (freeWalls D) before r)
    (e : Edge (hostOrder b)) (he : e∈G.edges) :
    Near ((group D e.low e.high).length:Rat) (f*f*(j:Rat)) r := by
  obtain ⟨sa,a,ha⟩ := named (live.active _ he).1
  obtain ⟨sb,h,hb⟩ := named (live.active _ he).2
  have apart := distinct live he ha hb
  have side (u : Bool) : before (bankRole u)=f := by cases u; exact x0; exact y0
  have held := rows [(bankRole sa,a),(bankRole sb,h)] ⟨by change 2≤4; decide,by simp [apart]⟩
  simpa only [FStock.guestCount,List.all_cons,List.all_nil,Bool.and_true,read_free,
    ha,hb,guestProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,side,
    Rat.mul_one,List.countP_eq_length_filter,group] using held

end BHPT.PathCase.StageG.Arm
