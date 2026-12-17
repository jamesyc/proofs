module
public import BHPT.PathCaseALocalActivation
public import BHPT.PathCaseMultiplicityExterior
public import BHPT.PathCaseMultiplicityBuilt

@[expose] public section

/-! The paid public witness is on permissive preactivation
templates; the actual exterior is on the real installed masks.
Changing permissions preserves every already sampled coordinate. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PinMerge

variable {v g j c : Nat} {P : BulkPaint v g c}
variable {Pre Post : Fin j→AtomTemplate v g}

structure ScopedActivation (A B : BulkProgram Pre P) (st : BulkStatus v g) (σ : BulkTape v g c)
    (Post : Fin j→AtomTemplate v g) where
  align : Pre=(fun a=>beforeActivation (Post a))
  ordinary : ∀ a,(((align ▸ A : BulkProgram (fun a=>beforeActivation (Post a)) P).menu a).installPermissions
    (Post a)).LocalAdmitted st σ
  reserve : ∀ a,(((align ▸ B : BulkProgram (fun a=>beforeActivation (Post a)) P).menu a).installPermissions
    (Post a)).LocalAdmitted st σ

namespace ScopedActivation
variable {A B : BulkProgram Pre P} {st : BulkStatus v g} {σ : BulkTape v g c}
    (scope : ScopedActivation A B st σ Post)
    (Q : PaidOrdinaryAtoms Pre)
    (uses : ∀ t∈Q.choices,t∈A.live st σ ∨ t∈B.live st σ)

noncomputable def paid : PaidOrdinaryAtoms Post := by
  obtain ⟨align,ordinary,reserve⟩ := scope
  subst Pre
  exact Q.activate_scoped A B st σ ordinary reserve uses

theorem paid_pick (a : Fin j) (x : Fin (Post a).free) (y : Fin (Pre a).free)
    (same : x.val=y.val) :
    ((scope.paid Q uses).pick a).atFree x=(Q.pick a).atFree y := by
  obtain ⟨align,ordinary,reserve⟩ := scope
  subst Pre
  have e : x=y := Fin.ext same
  cases e
  exact Q.activation_pick_exact A B st σ ordinary reserve uses a x

theorem paid_edges :
    (scope.paid Q uses).choices.flatMap AtomChoice.edges=Q.choices.flatMap AtomChoice.edges := by
  obtain ⟨align,ordinary,reserve⟩ := scope
  subst Pre
  exact Q.activation_edges_exact A B st σ ordinary reserve uses

theorem paid_slots :
    (scope.paid Q uses).choices.flatMap AtomChoice.slots=Q.choices.flatMap AtomChoice.slots := by
  obtain ⟨align,ordinary,reserve⟩ := scope
  subst Pre
  exact Q.activation_slots_exact A B st σ ordinary reserve uses

end ScopedActivation
end BHPT.AtomPrep

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PathCase StageG PinMerge
variable {g K w l b c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
    (M : B.Changes)
variable {keep : NativePort (hostOrder b) g→Bool} {tests : List (BulkWatch B.job)} {η : Rat}
variable (scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
  (R.table I.label I.slotOK I.edgeOK)) (Q : B.Built M keep tests η)

noncomputable def exterior_from_scoped : Exterior C b :=
  let D := S.trim C high ok
  let P := R.pay (scope.paid Q.paid Q.purchased)
  D.exterior I P C (fun _ _=>Iff.rfl) (D.untouched I P)

theorem exterior_from_scoped_endpoint (a : Tip C) :
    (S.exterior_from_scoped C high ok I B M scope Q).image (site C a).1 (site C a).2=
      (Q.paid.pick (S.locator C high ok a).1).atFree (S.actualSortedTip C high ok R a) := by
  have h := S.crop_tip_on_exact_sorted_exterior C high ok I R (scope.paid Q.paid Q.purchased) a
  dsimp only at h
  exact h.trans (scope.paid_pick Q.paid Q.purchased (S.locator C high ok a).1 _ _ rfl)

end BHPT.AtomPrep.Parity.Program
