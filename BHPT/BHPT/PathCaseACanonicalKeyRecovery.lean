module
public import BHPT.PathCaseACanonicalCatalogueKeys

@[expose] public section

/-! The selected installed labels recover an exact pre-enrolled key.
Auxiliary permissions are restored only after paying the literal
selected candidate support. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PinMerge AtomDecomposition.Expansion PathCase
variable {g K w l v : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (v0 : 0<v)

noncomputable def realized_path_key (label : (i : Fin g)→Fin (W.family i).order→Fin v)
    (a : Fin (S.trim C high ok).body.jobs.length) : NativeBoardKey (S.trim C high ok).body v :=
  ⟨a,R.nativeBoardFixed label a,R.prior label a,false⟩

theorem realized_path_key_mem {limit : Fin g→Nat} {N : Nat}
    (cost : (S.trim C high ok).body.Costed w N limit) (label : (i : Fin g)→Fin (W.family i).order→Fin v)
    (a : Fin (S.trim C high ok).body.jobs.length) :
    S.realized_path_key C high ok (R:=R) label a∈nativeBoardKeys (S.trim C high ok).body v :=
  native_board_registered R cost label a false

theorem realized_path_key_template
    (label : (i : Fin g)→Fin (W.family i).order→Fin v)
    (a : Fin (S.trim C high ok).body.jobs.length)
    (slots : Fin g→Fin v→Bool) (edges : Edge v→Bool) :
    S.path_key_template C high ok (R:=R) v0 (S.realized_path_key C high ok (R:=R) label a) =
      beforeActivation (R.table label slots edges a) := by
  let O := (R.origin a).sorted
  let D := (S.trim C high ok).body
  have recover : ∀ k : Fin O.fixed.length,
      S.path_key_labels C high ok (R:=R) v0 (S.realized_path_key C high ok (R:=R) label a)
        (D.job a).1 (O.fixed.get k)=label (D.job a).1 (O.fixed.get k) := by
    intro k
    unfold path_key_labels
    dsimp only [realized_path_key,nativeBoardFixed]
    have h : (D.job a).1=((S.trim C high ok).body.job a).1 := rfl
    erw [dite_eq_left h]
    change ((O.fixed.map (label (D.job a).1)).getD
      (O.fixed.idxOf (O.fixed.get k)) ⟨0,v0⟩)=_
    simp only [List.get_eq_getElem]
    rw [O.fixedDistinct.idxOf_getElem _ k.isLt,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem k.isLt]
    rfl
  change O.template (D.job a).1
    (S.path_key_labels C high ok (R:=R) v0 (S.realized_path_key C high ok (R:=R) label a) (D.job a).1)
    (fun _=>true) (fun _=>true) =
    O.template (D.job a).1 (label (D.job a).1) (fun _=>true) (fun _=>true)
  unfold OriginalAtom.template atomTemplateOfTree
  rw [funext recover]

end BHPT.AtomPrep.Parity.Program
