module
public import BHPT.PathCaseAMarkedCatalogue
public import BHPT.PathCaseP2CanonicalSpurs
public import BHPT.AtomBulkFinishDoorInvoice

@[expose] public section

/-! Assemble the original marked P3 board on the preactivation templates from pre-enrolled
catalogue lines and the one actual color window. This stage reads
the window; no matching is run while constructing the board. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary BulkPattern Decomp PathCase PinMerge
variable {g K w l b c m edits r : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))
variable {α p ρ δ e ε μ : Rat} {Paint : BulkPaint (hostOrder b) g c}
    {ink : BulkInk c} {H : List (HubPlacement (hostOrder b) g)}
    (lines : List (PathCatalogueLine Paint ink H K edits r p ρ))
    (α1 : 1≤α) (rate : (hostOrder b:Rat)*p≤α) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (cap : ∀ x,(rosterIncidence H x).length≤m)
    (st : BulkStatus (hostOrder b) g) (σ : BulkTape (hostOrder b) g c)
    (win : BulkWindow (pathCatalogue lines α1 rate cap ρ0 ρ1) st σ δ e ε μ)
    (sparse : SparsePalette (hostOrder b) g)
    (supply : InkSupply Paint ink (sparse.ground H r) ρ)

section
variable (cell : ∀ a : Fin (S.trim C high ok).body.jobs.length,BulkLocal (R.table I.label (fun _ _=>true) (fun _=>true) a) Paint ink (rosterHome H) r p ρ)
    (shape : ∀ a,(cell a).root=R.rooted I.label (fun _ _=>true) (fun _=>true) a)
    (space : ∀ a,(cell a).ground=(sparse.withEarlier H r (R.prior I.label a)).ground H r)

noncomputable def prepared_change (a : Fin (S.trim C high ok).body.jobs.length) : SpurChain (cell a).root :=
  (shape a).symm ▸ S.pathSpurs C high ok clean I.label (fun _ _=>true) (fun _=>true) a

local notation "Cat" => (pathCatalogue lines α1 rate cap ρ0 ρ1)

noncomputable def prepared_board (listedPlain : ∀ a,((cell a).book false).item∈(Cat).jobs) : BulkBoard R (hostOrder b) c where
  label := I.label
  slots := fun _ _=>true
  edges := fun _=>true
  paint := Paint
  ink := ink
  reach := r
  degree := m
  edits := edits
  p := p
  floor := ρ
  amp := α
  δ := δ
  error := e
  ε := ε
  μ := μ
  rate := rate
  bank := Cat
  status := st
  tape := σ
  window := win
  sparse := sparse
  supply := supply
  prior := R.prior I.label
  cell := cell
  shape := shape
  space := space
  admitted a := ⟨listedPlain a,⟨fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩⟩

local notation "Board" "[" P "]" => (S.prepared_board C high ok I lines α1 rate ρ0 ρ1 cap st σ win sparse supply cell shape space P)

include clean in
theorem prepared_board_current (listedPlain : ∀ a,((cell a).book false).item∈(Cat).jobs)
    (listed : ∀ a,((cell a).menu (S.prepared_change C high ok I clean cell shape a) false).item∈(Cat).jobs) :
    (Board[listedPlain]).Current (S.pathChanges C high ok clean Board[listedPlain]) := by
  intro a
  exact ⟨listed a,⟨fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩⟩

include clean in
theorem prepared_board_backup (listedPlain : ∀ a,((cell a).book false).item∈(Cat).jobs)
    (listed : ∀ a,((cell a).menu (S.prepared_change C high ok I clean cell shape a) true).item∈(Cat).jobs)
    :
    ∀ a,(Board[listedPlain]).bank.Active (Board[listedPlain]).status (Board[listedPlain]).tape
      (((Board[listedPlain]).policyAt (S.pathChanges C high ok clean Board[listedPlain]) true).menu a) :=
  fun a=>⟨listed a,⟨fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩⟩

end
end BHPT.AtomPrep.Parity.Program
