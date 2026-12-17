module
public import BHPT.PathChestProbeGrid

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


/-- Neither inequality family in this record mentions the repaired
graph or selected paths. They are simultaneous full-menu prices. -/
structure EForecast (E : EBook I G t) (L : SideLayout b) (J : FProgram (hostOrder b) f u)
    (A : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b)))
    (q : BulkSite (hostOrder b) m t→Rat) (δ : Role→Rat)
    (z Δ : Rat) (H l r : Nat) : Prop where
  gates : FrequencyTarget J L G A E.side E.roster.templates q Δ H l r
  words : PanelTarget E.roster.templates L (fun _ => none) G A M q
    (plannedPrice E δ) z Δ

theorem EForecast.result {H l r : Nat}
    {T : List (AtomChoice E.roster.templates)} {w : Fin T.length→Rat}
    (p : EForecast E L J A M (remain T w) δ z Δ H l r)
    (live : Live L G) (sl : ∀ i,E.side (L.left.toFun i)=false)
    (sr : ∀ i,E.side (L.right.toFun i)=true)
    (good : ∀ x∈T,E.roster.positionLegal x)
    (Q : PaidReading T w (gridE E L J A M) Δ) :
    Frequency J L (E.after Q.paid) A E.side H l r ∧
    Probed L (E.after Q.paid) A M δ z :=
  ⟨p.gates.run Q.paid (fun _ h => Q.read _ (List.mem_append.mpr (.inl h))),
    p.words.complete live sl sr Q.paid (fun _ m => good _ (Q.legal m))
      (fun _ h => Q.read _ (List.mem_append.mpr (.inr h)))⟩

end BHPT.PathCase.StageG
