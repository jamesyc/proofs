module
public import BHPT.AtomBulkFinishDoorFrame

@[expose] public section

/-! # Common program and protected palette for the two leaf policies -/

namespace BHPT.AtomPrep
open Coins Binary Nibble BulkPattern
variable {v g c j r : Nat} {S : AtomTemplate v g}
    {p ρ : Rat} {R : RootedBulk S} {E : EdgeLaw v}

theorem SpurChain.plain_ideal (B : TrialBounds E p) (pos : 0<S.free) :
    (SpurChain.plain R).ideal B pos=R.ideal B pos := by
  have pairs : (SpurChain.plain R).actualSteps B=R.actualSteps B :=
    SpurChain.plain_at B _ _
  have laws (A D : BulkPrior v S.free) (eq : A.mass=D.mass) (caps : A.cap=D.cap) : A=D := by
    cases A;cases D;cases eq;cases caps;rfl
  apply laws
  · exact congrArg BulkPrior.point pairs
  exact congrArg (fun T : List (RevealStep v p) => p^T.length) pairs

namespace PinMerge
variable {P : BulkPaint v g c} {I : BulkInk c} {home : Fin g→Fin v→Prop}
    {F : Fin j→AtomTemplate v g}

theorem BulkLocal.plain_menu (L : BulkLocal S P I home r p ρ) (aux : Bool) :
    L.menu (.plain L.root) aux=L.book aux := by
  rw [menu,SpurChain.plain_ideal]
  rfl

variable (L : ∀ a,BulkLocal (F a) P I home r p ρ)
    (U : ∀ a,SpurChain (L a).root)
noncomputable def policy (aux : Bool) : BulkProgram F P :=
  ⟨fun a => (L a).menu (U a) aux⟩

theorem no_spurs (aux : Bool) :
    policy L (fun a => SpurChain.plain (L a).root) aux=localBook L aux := by
  unfold policy localBook
  apply congrArg BulkProgram.mk
  funext a
  exact BulkLocal.plain_menu _ _

theorem policy_inked (aux : Bool) : (policy L U aux).Inked I aux :=
  ⟨fun _ _ => rfl,fun a => ⟨(L a).root,rfl⟩⟩

noncomputable def policyPalette : BulkPalette (policy L U false) (policy L U true) where
  reserveSlot := I.backupSlot
  reserveEdge := I.backupEdge
  mainSlot _ _ := I.fresh
  mainEdge a e _ := by
    change I.edge (L a).root false e≠I.backupEdge
    simp only [BulkInk.edge,Bool.false_eq_true,ite_false]
    split
    · exact I.paid
    exact I.direct
  backupSlot _ _ := rfl
  backupEdge _ _ _ := rfl

end PinMerge
end BHPT.AtomPrep
