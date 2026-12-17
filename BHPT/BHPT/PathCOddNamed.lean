module
public import BHPT.PathCChronological

@[expose] public section

/-! Once each anchored odd role uses its unique original crop ID, no crop
anchored at the discarded host survives. This identity crosses the sweep
splice without another hypothesis on the matched work. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

theorem Sweep.special_from_named
    (chosen : ∀ i (h : i∈OddActual.anchored A L.special),
      (⟨i,(OddActual.uniqueTip A L.special i h).1⟩ : CropAddress C) ∈ S.before) :
    ∀ a,startAt A a=L.special ∨ stopAt A a=L.special → a∈S.before := by
  intro a hit
  obtain ⟨i,k⟩ := a
  have find (d : Bool) (eq : OddActual.image A i (k,d)=L.special) :
      (⟨i,k⟩ : CropAddress C)∈S.before := by
    have h := (OddActual.anchored_mem A L.special i).mpr ⟨(k,d),eq⟩
    have p := congrArg Prod.fst (OddActual.unique_tip_same A L.special i h (k,d) eq)
    change k=(OddActual.uniqueTip A L.special i h).1 at p
    rw [p]
    exact chosen i h
  rcases hit with h|h
  · exact find false h
  · exact find true h

theorem Sweep.special_preserved {T : Sweep A} {L : SideLayout b}
    (h : S.before ⊆ T.before)
    (paid : ∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈S.before) :
    ∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈T.before :=
  fun a atSpecial => h (paid a atSpecial)

end BHPT.PathCase.StageG
