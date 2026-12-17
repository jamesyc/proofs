module
public import BHPT.PathCPanelRoots

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair DLaw ConditionalBanks


def full (_ : V) : Bool := true

@[simp]
theorem full_true (x : V) : full x = true := by simp [full]

/-- All the physical rectangles follow from fixed one-label census
before the relabelling and one bill for the intervening deletions. -/
structure Rows (F d ε : Rat) : Prop where
  physical : ∀ X Y : List V, X.Nodup → Y.Nodup → X.length+Y.length≤8 →
    (∀ x∈X,x≠L.special) → (∀ y∈Y,y≠L.special) →
    Near (((List.finRange b).countP (gates L G X Y)):Rat)
      (Arm.baseSize b d (X.length+Y.length)) ε
  row : ∀ i, ∀ X Y : List V, X.Nodup → Y.Nodup → X.length+Y.length≤8 →
    (∀ x∈X,x≠L.special) → (∀ y∈Y,y≠L.special) → ∀ a,
    Near (Arm.rowHits D i (gates L G X Y) a)
      (incoming F a*Arm.baseSize b d (X.length+Y.length)) ε

variable {D}

theorem hit_function (p q : V→Bool) (X Y : List V) :
    hit L (poolLabel G p X) (poolLabel G q Y) =
      fun i => gates L G X Y i && (p (L.left.toFun i) && q (L.right.toFun i)) := by
  funext i
  simp [hit,poolLabel,gates,Arm.sites,FStock.named,FStock.embed,Bool.and_assoc,
    Bool.and_comm,Bool.and_left_comm]

theorem grid {H : Graph (hostOrder b)} {A : List V} {S : List (V→Bool)}
  {F d ξ z : Rat} {r s : Nat}
    (P : Panel A L H G S d ξ z r)
    (all : Supported A L.special H S d ξ s full 1)
    (masks : ∀ i, Supported A L.special H S d ξ s (D.before i) F) :
    Rows D F d (radius r s ξ z) := by
  constructor
  · intro X Y nx ny sz ax ay
    have t := rectangle P all all nx ny sz ax ay
    simpa only [counted,hit_function,full_true,Bool.and_true,Rat.one_mul] using t
  · intro i X Y nx ny sz ax ay a
    have l := rectangle P (masks i) all nx ny sz ax ay
    have u := rectangle P all (masks i) nx ny sz ax ay
    have v := rectangle P (masks i) (masks i) nx ny sz ax ay
    cases a
    · simpa [Arm.rowHits,Arm.tallyAt,Arm.both,bit,incoming,
        FStock.named,FStock.embed,counted,hit_function] using l
    · simpa [Arm.rowHits,Arm.tallyAt,Arm.both,bit,incoming,
        FStock.named,FStock.embed,counted,hit_function] using u
    · simpa [Arm.rowHits,Arm.tallyAt,Arm.both,bit,incoming,
        FStock.named,FStock.embed,counted,hit_function] using v

end BHPT.PathCase.StageG.CPanel
