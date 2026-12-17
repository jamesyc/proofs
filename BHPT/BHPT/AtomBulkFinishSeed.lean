module
public import BHPT.AtomBulkFinishPulse

@[expose] public section

/-! # A label-free catalogue of source observables

Before any label of the ordinary schedule is known, a seed names
the trial kernels and the static palette. Evaluation uses the
topology of the sorted job, with a constant filler for *all* its
labels and neither resource mask enabled. The filler is never read:
the row is evaluated at its argument u.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}


structure BulkSeed (R : D.Expansion) (v c : Nat) where
  paint : BulkPaint v g c
  ink : BulkInk c
  status : BulkStatus v g
  tape : BulkTape v g c
  hubs : List (HubPlacement v g)
  reach : Nat
  sparse : SparsePalette v g
  p : Rat
  law : Fin D.jobs.length→EdgeLaw v
  trials : ∀ a,TrialBounds (law a) p

namespace BulkSeed
variable (S : BulkSeed R v c)

def filler (d : Fin v) (j : Fin g) (_ : Fin (F j).order) := d

noncomputable abbrev rooted (d : Fin v) :=
  R.rooted (filler d) (fun _ _ => false) (fun _ => false)

noncomputable abbrev emptyRow (d : Fin v) :=
  R.table (filler d) (fun _ _ => false) (fun _ => false)

abbrev Site (d : Fin v) (a) := Fin ((emptyRow (R:=R) d) a).free

open scoped Classical in
noncomputable def bare (a : Fin D.jobs.length) (d u : Fin v) (X : BulkPattern v) (t : Nat) (reg : Prop) : Rat :=
  if (¬R.ExceptionalPrimary a ∧ reg) ∧ 0<(emptyRow (R:=R) d a).fixed then
    (if (S.sparse.ground S.hubs S.reach).clear (pins X) u then
      (if t+1=(emptyRow (R:=R) d a).free
        then edgeFactor S.paint S.status S.tape S.ink.ordinaryEdge d u else 1) *
        unitPrice (rooted (R:=R) d a) (S.trials a) X u else 0)
      - unitAverage (rooted (R:=R) d a) (S.trials a) X
  else 0

noncomputable def slot (y : Fin v)
    (q : (a : Fin D.jobs.length)→Site (R:=R) y a→Rat)
    (a) (x : Site (R:=R) y a) (u : Fin v) :=
  q a x * S.bare a y u (single (emptyRow (R:=R) y a).free x.val y) x.val
    (¬(rooted (R:=R) y a).Special x.val)

noncomputable def corner (y z : Fin v) (a) (x : Site (R:=R) z a) (u : Fin v) :=
  if x.val+1<(emptyRow (R:=R) z a).free then
    let p := (rooted (R:=R) z a).parent x.val
    S.bare a z u (double (emptyRow (R:=R) z a).free x.val p y z) p
      (¬(rooted (R:=R) z a).Special x.val ∧ ¬(rooted (R:=R) z a).Special p)
  else 0

noncomputable def load (i : Fin g) (d : Fin v) (targets : Trace v)
    (f : (a : Fin D.jobs.length)→Site (R:=R) d a→Fin v→Rat) : BulkPulse D i v where
  raw := R.sitePost (filler d) (fun _ _ => false) (fun _ => false) i .primary []
    (fun a x _ => f a x)
  veto P := priorFar (rosterHome S.hubs) S.reach P targets

noncomputable def atSlot (i : Fin g) (y : Fin v)
    (q : (a : Fin D.jobs.length)→Site (R:=R) y a→Rat) : BulkPulse D i v :=
  S.load i y [y] (S.slot y q)

noncomputable def atEdge (i : Fin g) (y z : Fin v) : BulkPulse D i v :=
  S.load i z [y,z] (S.corner y z)

end BulkSeed

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable def seed : BulkSeed R v c :=
  ⟨B.paint,B.ink,B.status,B.tape,B.bank.roster,B.reach,B.sparse,B.p,
    fun a => (B.cell a).source,fun a => (B.cell a).trials⟩

theorem precompute {a} (T : B.Entry a) (u : Fin v) :
    T.increment [] (R.ExceptionalPrimary a) u =
      B.seed.bare a T.pivot u T.shape T.position T.regular := by
  classical
  have no : T.past [] := fun _ h => False.elim (List.not_mem_nil h)
  simp only [BulkDemand.increment,no,and_true,BulkDemand.live,
    BulkDemand.source,BulkDemand.target,BulkDemand.fuel,B.shape]
  rfl

theorem slot_static (i : Fin g) (y : Fin v) (q : B.Field Rat) (ok : B.coefficients q) :
    (B.census i y q ok).pulse=B.seed.atSlot i y q := by
  have eq : (B.census i y q ok).unmasked=B.seed.slot y q := by
    funext a x u
    simp only [BulkReport.unmasked,B.precompute]
    dsimp only [census,BulkDemand.one,BulkSeed.slot]
    simp only [B.shape]
    rfl
  unfold BulkReport.pulse
  rw [eq]
  rfl

theorem edge_static (i : Fin g) (y z : Fin v) :
    (B.inner i y z).pulse=B.seed.atEdge i y z := by
  have eq : (B.inner i y z).unmasked=B.seed.corner y z := by
    funext a x u
    rw [BulkReport.unmasked,B.precompute]
    dsimp only [inner]
    by_cases h : x.val+1<(B.job a).free
    · rw [ite_eq_left h,Rat.one_mul,path,dite_eq_left h]
      dsimp only [BulkDemand.two]
      simp only [B.shape]
      unfold BulkSeed.corner
      split
      · rfl
      exact False.elim ((by assumption : ¬x.val+1<(BulkSeed.emptyRow (R:=R) z a).free) h)
    rw [ite_eq_right h,Rat.zero_mul]
    unfold BulkSeed.corner
    split
    · rename_i k;exact False.elim (h k)
    rfl
  unfold BulkReport.pulse
  rw [eq]
  rfl

end BulkBoard
end BHPT.AtomPrep.PinMerge
