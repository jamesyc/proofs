module
public import BHPT.PathCaseACanonicalMenus
public import BHPT.PathCaseAPreparedBoard

@[expose] public section

/-! Actual P3 caller: a single pre-bank of original keys is specialized to
the installed labels after exposure. All three used menus are proved in
that same bank; none of their memberships is a caller hypothesis. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PinMerge AtomDecomposition.Expansion PathCase
variable {g K w l b c d m r : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))
variable {α p ρ δ e ε μ : Rat} {Paint : BulkPaint (hostOrder b) g c}
    {ink : BulkInk c} {H : List (HubPlacement (hostOrder b) g)}
    {limit : Fin g→Nat} {N : Nat}
    (cost : (S.trim C high ok).body.Costed w N limit)
    (A : SparsePalette (hostOrder b) g)
    (law : Fin (S.trim C high ok).body.jobs.length→EdgeLaw (hostOrder b))
    (trials : ∀ a,TrialBounds (law a) p) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (supply : ∀ L : SparsePalette (hostOrder b) g,InkSupply Paint ink (L.ground H r) ρ)
    (hcap : ∀ x,(rosterIncidence H x).length≤d)
    (thin : ∀ x,(A.forbidden x).length≤d)
    (α1 : 1≤α) (rate : (hostOrder b:Rat)*p≤α)
    (cap : ∀ x,(rosterIncidence H x).length≤m)

private theorem board_order_pos (b : Nat) : 0<hostOrder b := by unfold hostOrder; omega
local notation "vpos" => (board_order_pos b)
local notation "Lines" => (S.canonical_path_lines C high ok clean vpos A law trials ρ0 supply hcap thin)
local notation "Cat" => (pathCatalogue Lines α1 rate cap ρ0 ρ1)
variable (good : ∀ a,S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r)
    (by unfold hostOrder; omega) (S.realized_path_key C high ok (R:=R) I.label a))

local notation "Cell" => (fun a=>S.canonical_path_cell C high ok vpos A law trials ρ0 supply I.label a (good a))
local notation "Shape" => (fun a=>S.canonical_path_cell_root C high ok vpos A law trials ρ0 supply I.label a (good a))
local notation "Ground" => (fun a=>S.canonical_path_cell_ground C high ok vpos A law trials ρ0 supply I.label a (good a))

include cost in
theorem canonical_path_menu_registered (a : Fin (S.trim C high ok).body.jobs.length) (mark aux : Bool) :
    (if mark then (Cell a).menu (S.prepared_change C high ok I clean Cell Shape a) aux
      else (Cell a).book aux).item∈(Cat).jobs := by
  let k := S.realized_path_key C high ok (R:=R) I.label a
  have m := S.realized_path_key_mem C high ok (R:=R) cost I.label a
  let L := S.path_catalogue_line C high ok clean vpos A law trials ρ0 supply hcap thin k m (good a)
  have reg := S.canonical_path_line_mem C high ok clean vpos A law trials ρ0 supply hcap thin k m rfl (good a)
  have mem := path_catalogue_registered Lines α1 rate cap ρ0 ρ1 L reg mark aux
  have q := S.canonical_path_cell_menu_item C high ok clean vpos A law trials ρ0 supply I.label a (good a) mark aux
  exact q.symm ▸ mem

variable (st : BulkStatus (hostOrder b) g) (σ : BulkTape (hostOrder b) g c)
    (win : BulkWindow (pathCatalogue
      (S.canonical_path_lines C high ok clean (by unfold hostOrder; omega) A law trials ρ0 supply hcap thin)
      α1 rate cap ρ0 ρ1) st σ δ e ε μ)

local notation "Plain" =>
  (fun a=>S.canonical_path_menu_registered C high ok I clean cost A law trials ρ0 ρ1 supply hcap thin α1 rate cap good a false false)

noncomputable def canonical_path_board : BulkBoard R (hostOrder b) c :=
  S.prepared_board C high ok I Lines α1 rate ρ0 ρ1 cap st σ win A (supply A) Cell Shape Ground Plain

local notation "Board" =>
  (S.canonical_path_board C high ok I clean cost A law trials ρ0 ρ1 supply hcap thin α1 rate cap good st σ win)

theorem canonical_path_current : (Board).Current (S.pathChanges C high ok clean Board) :=
  S.prepared_board_current C high ok I clean Lines α1 rate ρ0 ρ1 cap st σ win A (supply A) Cell Shape Ground Plain
    (fun a=>S.canonical_path_menu_registered C high ok I clean cost A law trials ρ0 ρ1 supply hcap thin α1 rate cap good a true false)

theorem canonical_path_backup : ∀ a,(Board).bank.Active (Board).status (Board).tape
    (((Board).policyAt (S.pathChanges C high ok clean Board) true).menu a) :=
  S.prepared_board_backup C high ok I clean Lines α1 rate ρ0 ρ1 cap st σ win A (supply A) Cell Shape Ground Plain
    (fun a=>S.canonical_path_menu_registered C high ok I clean cost A law trials ρ0 ρ1 supply hcap thin α1 rate cap good a true true)

end BHPT.AtomPrep.Parity.Program
