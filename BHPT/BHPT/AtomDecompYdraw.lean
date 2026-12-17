module
public import BHPT.AtomDecompYactual

@[expose] public section

/-! One shared injection solves the predeclared polynomial
catalogue, including mixed guest- and group-normalized tests.
The selected old labels support *every* compatible continuation.
Claims on the new sites are explicit summands, not predictions
of a later conditioned event. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Nibble Coins PinSample PinMerge
variable {g K N v t e r : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L M : Fin g→Nat} {Z : List (Fin v)} {z C : Rat}
variable (R : D.Expansion) (origin : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (edge : Edge v→Bool) (A : U.Scaffold v)
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r))

noncomputable def centered (q : Lens g) (f : R.Both origin s edge)
    (label : (i : Fin g)→Fin (F i).order→Fin v) :=
  let b := R.invoice origin s edge q f
  R.collected origin s edge q f label-
    (A.skelScore b+A.forecast B b+Scaffold.newScore U b label)

theorem centered_labels {J : List (List B.Copy)} (paid : Joint B.stock J)
    (q : Lens g) (f : R.Both origin s edge) (P : D.Costed t N L) (crop : D.Recrop U)
    (c : U.Commission N e z (R.invoice origin s edge q f))
    {label : (i : Fin g)→Fin (F i).order→Fin v} (keep : A.extendsOld (B.allocation paid) label) :
    R.centered origin s edge A B q f label =
      A.paidScore (B.allocation paid) (R.invoice origin s edge q f)-
        A.forecast B (R.invoice origin s edge q f) := by
  unfold centered
  dsimp only
  rw [R.collected_exact origin s edge q f label A _ P crop keep c.paid c.row.off]
  grind

theorem choose_actual {ι : Type} (T : List ι)
    (q : ι→Lens g) (f : ι→R.Both origin s edge)
    (ready : U.Ready M t N e z C) (P : D.Costed t N L) (crop : D.Recrop U)
    (z0 : 0<z)
    (lim : ∀ b i u,R.Priced origin s edge i u (q b).path (f b i u)
        (C/((q b).spread N:Rat)))
    (few : T.length≤N^e) (other : List (Alarm B.stock))
    (room : (other.map Alarm.cost).sum<7/8) :
    ∃ J,∃ paid : Joint B.stock J,
      (∀ b∈T,∀ label,A.extendsOld (B.allocation paid) label→
        let d := R.centered origin s edge A B (q b) (f b) label
        (-z)<d ∧ d<z) ∧
      (∀ a∈other,a.signal J=false) := by
  let plans := fun b => R.register origin s edge (q b) (f b) ready P crop (lim b)
  obtain ⟨J,paid,yes,remain⟩ := A.choose_portfolio B T
    (fun b => R.invoice origin s edge (q b) (f b)) plans z0 ready.log_min few other room
  refine ⟨J,paid,?_,remain⟩
  intro b m label keep
  rw [R.centered_labels origin s edge A B paid (q b) (f b) P crop (plans b) keep]
  exact yes b m

end BHPT.AtomPrep.AtomDecomposition.Expansion
