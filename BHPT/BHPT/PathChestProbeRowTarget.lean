module
public import BHPT.PathChestProbeRowWords

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {q : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {δ : Role→Rat} {z Δ : Rat}


def guestProduct (j : Nat) (δ : Role→Rat) (W : List (Site b)) :=
  (W.map fun u => δ u.1).prod * (j:Rat)

def RowTarget (D : DBook I L G j q)
    (u : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat)
    (δ : Role→Rat) (z Δ : Rat) :=
  ∀ W, SignedWord W →
    Near ((rowPanel D W).score u) (guestProduct j δ W) (z-Δ*(hostOrder b:Rat))

def actualRows (L : SideLayout b) (A : List (Fin j×Fin b))
    (M : Fin j → List (Fin (hostOrder b))) (δ : Role→Rat) (z : Rat) :=
  ∀ W, SignedWord W →
    Near (FStock.guestCount (fun i => W.all (rowTerm L A M i)))
      (guestProduct j δ W) z

theorem RowTarget.actual
    {u : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat}
    (t : RowTarget D u δ z Δ) (P : PaidOrdinaryAtoms D.roster.templates)
    (read : ∀ W∈rowTests D,Read W P u Δ) :
    actualRows L D.pending (afterWalls D P) δ z := by
  intro W e
  have h := read _ (List.mem_map.mpr ⟨W,rowList_iff.mpr e,rfl⟩)
  unfold Read at h
  rw [row_actual] at h
  exact ((box_near h).combine (t W e)).grow (by grind only)

theorem actualRows.transfer (a : actualRows L A M δ z)
    (W : List (Site b)) (e : SignedWord W)
    (f : Fin j→Bool) (k : Rat)
    (same : ∀ i,W.all (rowTerm L A M i)=f i)
    (price : guestProduct j δ W = k) :
    Near (FStock.guestCount f) k z := by
  have t := a W e
  rw [show (fun i => W.all (rowTerm L A M i))=f from funext same,price] at t
  exact t

end BHPT.PathCase.StageG
