module
public import BHPT.PathChestProbeRowTarget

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


/-- A uniform inventory of at most four row sites covers all the
different combinations (including the ordered two-duty count).
Equal physical indices never enter a test with multiplicity. -/
theorem actualRows.census (a : actualRows L A M δ z) :
    Census L A M δ z := by
  constructor
  · intro x
    apply a.transfer [(.z,x)]
    · simp [SignedWord]
    · intro i; simp [rowTerm]
    · simp [guestProduct]
  · intro v
    apply a.transfer [(.z,v.z),(.x,v.x),(.y,v.y)]
    · simp [SignedWord,v.x_ne_y,v.z_ne_x,v.z_ne_y]
    · intro i; simp [rowTerm,paired]
    · simp only [guestProduct,slots,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
      grind only
  · intro v x ux uy uz
    apply a.transfer [(.z,x),(.z,v.z),(.x,v.x),(.y,v.y)]
    · simp [SignedWord,v.x_ne_y,v.z_ne_x,v.z_ne_y,ux,uy,uz]
    · intro i; simp [rowTerm,paired]
    · simp only [guestProduct,slots,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
      grind only
  · intro v
    apply a.transfer [(.x,v.x),(.y,v.y)]
    · simp [SignedWord,v.x_ne_y]
    · intro i; simp [rowTerm,paired]
    · simp [guestProduct,slots]
  · intro v w xx xy yx yy
    apply a.transfer [(.x,v.x),(.y,v.y),(.x,w.x),(.y,w.y)]
    · simp [SignedWord,v.x_ne_y,w.x_ne_y,xx.symm,xy.symm,yx.symm,yy.symm]
    · intro i; simp [rowTerm,paired,Bool.and_assoc]
    · simp only [guestProduct,slots,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
      grind only

end BHPT.PathCase.StageG
