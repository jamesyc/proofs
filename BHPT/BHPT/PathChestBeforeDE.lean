module
public import BHPT.PathChestRoundedPacking
public import BHPT.PathCaseDReceipt
public import BHPT.PathCaseEBook

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

def lengthAt (a : CropAddress C) := ((C a.1).kind a.2).length

def startAt (A : Exterior C b) (a : CropAddress C) :=
  A.image a.1 (((C a.1).request a.2).site 0)

def stopAt (A : Exterior C b) (a : CropAddress C) :=
  A.image a.1 (((C a.1).request a.2).site (Fin.last (lengthAt a)))

def pairedAddr (D : DBook A L G j q) (i : Fin j) (z : Fin q) : CropAddress C :=
  ⟨D.guest i,D.crop i z⟩

/-- Original paths already paid (through stage C). They use only
real edges outside the graph on which D is to start. -/
structure Earlier (A : Exterior C b) (G : Graph (hostOrder b)) where
  early : CropAddress C → Prop
  run : ∀ a, early a → Run A.residual (lengthAt a)
  ends : ∀ a h, aligned ((run a h).site 0) ((run a h).site (Fin.last _))
    (startAt A a) (stopAt A a)
  old : ∀ a h x, ¬(C a.1).cutInterior x → ¬(run a h).interior (A.image a.1 x)
  separate : ∀ (a c : CropAddress C) ha hc x, a.1=c.1 → (run a ha).interior x → (run c hc).interior x → a=c
  unique : ∀ a c ha hc e, e∈(run a ha).edges → e∈(run c hc).edges → a=c
  out : ∀ a h e, e∈(run a h).edges → e∉G.edges

/-- A J1 row and its immutable original crop; the path can be
installed in either direction. -/
structure LongRows (J : FProgram (hostOrder b) g n) (A : Exterior C b) where
  owner : Fin g → Fin m
  inj : ∀ {i h}, owner i = owner h → i=h
  addr : Fin n → CropAddress C
  guest : ∀ i, (addr i).1 = owner (J.guest i)
  eleven : ∀ i, lengthAt (addr i) = 11
  ends : ∀ i, aligned (J.ends i).1 (J.ends i).2 (startAt A (addr i)) (stopAt A (addr i))
  closed : ∀ i x, ¬(C (owner i)).cutInterior x → J.free i (A.image (owner i) x) = false

end BHPT.PathCase.StageG
