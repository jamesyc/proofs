module
public import BHPT.PathCaseACanonicalKeyRecovery

@[expose] public section

/-! Recover the ordinary and both marked menus literally from a key enrolled
before the draw. The reindexing changes no source law or marked position. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PinMerge AtomDecomposition.Expansion PathCase
variable {g K w l v c b r : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion}
    (clean : R.clean (S.flagged C high ok)) (v0 : 0<v)
variable {p ρ : Rat} {Paint : BulkPaint v g c} {ink : BulkInk c} {H : List (HubPlacement v g)}
    (A : SparsePalette v g) (law : Fin ((S.trim C high ok).body).jobs.length→EdgeLaw v)
    (trials : ∀ a,TrialBounds (law a) p) (ρ0 : 0<ρ)
    (supply : ∀ L : SparsePalette v g,InkSupply Paint ink (L.ground H r) ρ)
variable (label : (i : Fin g)→Fin (W.family i).order→Fin v)
    (a : Fin (S.trim C high ok).body.jobs.length)

local notation "Key" => (S.realized_path_key C high ok (R:=R) label a)
local notation "Src" => (S.path_key_template C high ok (R:=R) v0 Key)
local notation "Dst" => (R.table label (fun _ _=>true) (fun _=>true) a)
variable (good : S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r) v0
    (S.realized_path_key C high ok (R:=R) label a))

private theorem live_path_template : Src = Dst :=
  S.realized_path_key_template C high ok v0 label a (fun _ _=>true) (fun _=>true)

local notation "Old" => (S.path_key_cell C high ok v0 A law trials ρ0 supply Key good)

noncomputable def canonical_path_cell : BulkLocal Dst Paint ink (rosterHome H) r p ρ :=
  (S.live_path_template C high ok v0 label a) ▸ Old

local notation "Cell" => (S.canonical_path_cell C high ok v0 A law trials ρ0 supply label a good)

private theorem rooted_ext {Q : AtomTemplate v g} (x y : RootedBulk Q)
    (p : x.parent=y.parent) (i : x.primary=y.primary) : x=y := by
  cases x
  cases y
  simp_all

theorem canonical_path_cell_root : (Cell).root =
    R.rooted label (fun _ _=>true) (fun _=>true) a := by
  have aux (Q : AtomTemplate v g) (eq : Src=Q) :
      let L : BulkLocal Q Paint ink (rosterHome H) r p ρ := eq ▸ Old
      L.root.parent=(R.origin a).parent ∧ L.root.primary=(R.origin a).primary := by
    subst Q
    exact ⟨rfl,rfl⟩
  obtain ⟨p,i⟩ := aux _ (S.live_path_template C high ok v0 label a)
  exact rooted_ext _ _ p i

theorem canonical_path_cell_ground : (Cell).ground=(A.withEarlier H r (R.prior label a)).ground H r := by
  have aux (Q : AtomTemplate v g) (eq : Src=Q) :
      let L : BulkLocal Q Paint ink (rosterHome H) r p ρ := eq ▸ Old
      L.ground=(A.withEarlier H r (R.prior label a)).ground H r := by
    subst Q
    rfl
  exact aux _ (S.live_path_template C high ok v0 label a)

private theorem spurs_ext {Q : AtomTemplate v g} {U : RootedBulk Q} (x y : SpurChain U)
    (e : x.marked=y.marked) : x=y := by
  cases x
  cases y
  simp_all

include clean in
theorem canonical_path_cell_menu_item (mark aux : Bool) :
    let U : SpurChain (Cell).root := (S.canonical_path_cell_root C high ok v0 A law trials ρ0 supply label a good).symm ▸
      S.pathSpurs C high ok clean label (fun _ _=>true) (fun _=>true) a
    let V : SpurChain (Old).root := S.pathSpurs C high ok clean (S.path_key_labels C high ok v0 Key)
      (fun _ _=>true) (fun _=>true) a
    (if mark then (Cell).menu U aux else (Cell).book aux).item =
      (if mark then (Old).menu V aux else (Old).book aux).item := by
  intro U V
  have transport (Q : AtomTemplate v g) (eq : Src=Q)
      (L : BulkLocal Q Paint ink (rosterHome H) r p ρ) (s : L=(eq ▸ Old))
      (J : SpurChain L.root) (agree : J.marked=V.marked) :
      (if mark then L.menu J aux else L.book aux).item =
        (if mark then (Old).menu V aux else (Old).book aux).item := by
    subst Q
    subst L
    cases spurs_ext J V agree
    rfl
  apply transport Dst (S.live_path_template C high ok v0 label a) (Cell) rfl U
  have keep {Q : AtomTemplate v g} {L L' : RootedBulk Q} (eq : L=L') (D : SpurChain L) :
      (show SpurChain L' from eq ▸ D).marked=D.marked := by
    subst L'
    rfl
  rw [keep]
  rfl

end BHPT.AtomPrep.Parity.Program
