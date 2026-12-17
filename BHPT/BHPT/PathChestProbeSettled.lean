module
public import BHPT.PathChestProbeInventoryPrice

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {t f u : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {E : EBook I G t}
  {J : FProgram (hostOrder b) f u} {δ : Role → Rat} {z Δ : Rat}


theorem rates_exact (live : Live L G)
    (sl : ∀ i,E.side (L.left.toFun i)=false)
    (sr : ∀ i,E.side (L.right.toFun i)=true)
    (P : PaidOrdinaryAtoms E.roster.templates)
    (ok : ∀ x∈P.choices,E.roster.positionLegal x) :
    plannedPrice (j:=j) E δ=sourcePrice L (E.after P) δ := by
  have side := owed_exact live sl sr P ok
  have actual : Live L (E.after P) := live.inherit_sub
    (fun _ h => (SmallCore.Hall.mem_without.mp h).1)
  have h := all_stock actual
  have paid := (E.ledger P).length_eq
  rw [List.length_append,seven_volume] at paid
  have c : transverse E=crossStock L (E.after P) := by
    rw [transverse,side,side]
    omega
  rw [plannedPrice,c,sourcePrice]
  simp only [side]
  rfl

theorem PanelTarget.complete
    (live : Live L G)
    (sl : ∀ i,E.side (L.left.toFun i)=false)
    (sr : ∀ i,E.side (L.right.toFun i)=true)
    {q : BulkSite (hostOrder b) m t→Rat}
    (fit : PanelTarget E.roster.templates L (fun _ => none) G A M q
      (plannedPrice E δ) z Δ)
    (P : PaidOrdinaryAtoms E.roster.templates)
    (ok : ∀ x∈P.choices,E.roster.positionLegal x)
    (read : ∀ W∈panels E.roster.templates L (fun _ => none) G A M,Read W P q Δ) :
    Probed L (E.after P) A M δ z := by
  have x := fit.run P read
  rw [rates_exact live sl sr P ok] at x
  exact x

end BHPT.PathCase.StageG
