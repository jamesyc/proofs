module
public import BHPT.PathChestPaidParityBridge

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

variable {I : Earlier A G} {V : LongRows J A}


structure Live (L : SideLayout b) (G : Graph (hostOrder b)) : Prop where
  active : ∀ e∈G.edges,e.low≠L.special ∧ e.high≠L.special
  noMate : ∀ a,L.arc (a,a)∉G.edges

theorem Live.inherit_sub {H : Graph (hostOrder b)} (l : Live L G)
    (s : H.edges ⊆ G.edges) : Live L H :=
  ⟨fun e he => l.active e (s he),fun a h => l.noMate a (s h)⟩

theorem Live.two {E : EBook A (D.afterGraph P) t} (l : Live L G)
    (R : PaidOrdinaryAtoms E.roster.templates) :
    Live L (E.after R) :=
  l.inherit_sub (fun _ h => (Hall.mem_without.mp (Hall.mem_without.mp h).1).1)

/-- Measurements not forced by counting. The parity, center, absence
of remaining same-index edges and exact signed totals are purposely
absent. In particular the volume of eligible next choices is measured
only on the active host. -/
structure Frequency (J : FProgram (hostOrder b) g n) (L : SideLayout b)
    (G : Graph (hostOrder b)) (S : List (Fin j × Fin b)) (side : Fin (hostOrder b) → Bool)
    (h l r : Nat) : Prop where
  menus : ∀ a c (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 → L.special∉Y →
    4*(hostOrder b/h) ≤ (PathMenu.eligible G (J.staticGate side a c) (0:Fin 12) Y).length
  common : ∀ x y, x≠y → x≠L.special → y≠L.special → g ≤ l*(goodRows J x y).length
  uniform : ∀ x,(FDiscrepancy side G (L.pendingPairs S) (requestsOf J) x).natAbs ≤ 4*r

end BHPT.PathCase.StageG
