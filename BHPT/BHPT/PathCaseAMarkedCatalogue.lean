module
public import BHPT.AtomDecompANmenu
public import BHPT.TerminalOrdinaryEnroll

@[expose] public section

/-! Register both baseline and canonically marked local programs
*before* exposing the outer/plan/color tape. Ordinary and backup
membership then require no appeal to a plain-policy sample. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary Decomp AtomDecomposition
variable {v g c K d b r : Nat} {p ρ α : Rat} {P : BulkPaint v g c}
    {ink : BulkInk c} {H : List (HubPlacement v g)}

/-- One literal pre-draw catalogue key. The local seeded kernel,
ghost predecessor mask, and marked positions are fixed here. -/
structure PathCatalogueLine (P : BulkPaint v g c) (ink : BulkInk c)
    (H : List (HubPlacement v g)) (K b r : Nat) (p ρ : Rat) where
  template : AtomTemplate v g
  cell : BulkLocal (beforeActivation template) P ink (rosterHome H) r p ρ
  palette : SparsePalette v g
  exactGround : cell.ground=palette.ground H r
  thin : ∀ x,(palette.forbidden x).length≤b
  separated : spread (rosterHome H) r (bulkBase template)
  rank : template.free≤K
  boundary : template.fixed≤2
  changes : SpurChain cell.root

namespace PathCatalogueLine
variable (L : PathCatalogueLine P ink H K b r p ρ)

noncomputable def program (mark aux : Bool) : BulkMenu (beforeActivation L.template) P :=
  if mark then L.cell.menu L.changes aux else L.cell.book aux

noncomputable def entries := [L.program false false,L.program false true,L.program true false,L.program true true].map
  (fun m=>m.item)

theorem entry_mem (mark aux : Bool) : (L.program mark aux).item∈L.entries := by
  cases mark <;> cases aux <;> simp [entries]

theorem entries_read {u : MenuItem P} (hu : u∈L.entries) : ∃ mark aux,(L.program mark aux).item=u := by
  simp only [entries,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hu
  rcases hu with h|h|h|h
  · exact ⟨false,false,h.symm⟩
  · exact ⟨false,true,h.symm⟩
  · exact ⟨true,false,h.symm⟩
  · exact ⟨true,true,h.symm⟩

theorem program_fence (mark aux : Bool) :
    (L.program mark aux).item.2.Static ((L.palette.ground H r).exclusions (beforeActivation L.template)) := by
  rw [←L.exactGround]
  cases mark
  · exact L.cell.fence aux
  · exact L.cell.marked_fence L.changes aux

theorem program_calibrated (α1 : 1≤α) (rate : (v:Rat)*p≤α) (mark aux : Bool) :
    (L.program mark aux).item.2.Calibrated K α ρ := by
  cases mark
  · exact L.cell.calibration aux α1 rate L.rank
  · exact L.cell.marked_calibration L.changes aux α1 rate L.rank

end PathCatalogueLine

variable (L : List (PathCatalogueLine P ink H K b r p ρ))

noncomputable def pathCatalogue (α1 : 1≤α) (rate : (v:Rat)*p≤α)
    (cap : ∀ x,(rosterIncidence H x).length≤d) (ρ0 : 0<ρ) (ρ1 : ρ≤1) :
    PublicBulk P K d b r α ρ := by
  classical
  let E := L.flatMap PathCatalogueLine.entries
  let line (u : MenuItem P) (h : u∈E) := Classical.choose (List.mem_flatMap.mp h)
  have orig (u : MenuItem P) (h : u∈E) := Classical.choose_spec (List.mem_flatMap.mp h)
  refine ⟨E,H,(fun u=>if h:u∈E then (line u h).palette else ⟨fun _=>[],fun _ _ m=>nomatch m⟩),
    cap,?_,?_,?_,?_,?_,ρ0,ρ1⟩
  · intro u h x
    rw [dite_eq_left h]
    exact (line u h).thin x
  · intro u h
    let t := line u h
    obtain ⟨m,a,eq⟩ := t.entries_read (orig u h).2
    exact (congrArg (fun e : MenuItem P=>spread (rosterHome H) r (bulkBase e.1)) eq).mp t.separated
  · intro u h
    rw [dite_eq_left h]
    let t := line u h
    obtain ⟨m,a,eq⟩ := t.entries_read (orig u h).2
    exact (congrArg (fun e : MenuItem P=>e.2.Static ((t.palette.ground H r).exclusions e.1)) eq).mp
      (t.program_fence m a)
  · intro u h
    obtain ⟨m,a,eq⟩ := (line u h).entries_read (orig u h).2
    rw [←eq]
    exact (line u h).program_calibrated α1 rate m a
  · intro u h
    obtain ⟨m,a,eq⟩ := (line u h).entries_read (orig u h).2
    rw [←eq]
    exact (line u h).boundary

theorem path_catalogue_registered (α1 : 1≤α) (rate : (v:Rat)*p≤α)
    (cap : ∀ x,(rosterIncidence H x).length≤d) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (u : PathCatalogueLine P ink H K b r p ρ) (h : u∈L) (m a : Bool) :
    (u.program m a).item∈(pathCatalogue L α1 rate cap ρ0 ρ1).jobs :=
  List.mem_flatMap.mpr ⟨u,h,u.entry_mem m a⟩

theorem path_catalogue_count (α1 : 1≤α) (rate : (v:Rat)*p≤α)
    (cap : ∀ x,(rosterIncidence H x).length≤d) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (power : Nat) (v2 : 2≤v) (many : L.length≤v^power) :
    (catalogueOf (pathCatalogue L α1 rate cap ρ0 ρ1).jobs).length≤v^((power+2)+(3*K+1)) := by
  apply (pathCatalogue L α1 rate cap ρ0 ρ1).count v2
  change (L.flatMap PathCatalogueLine.entries).length≤v^(power+2)
  rw [Nat.pow_add]
  have bound : (L.flatMap PathCatalogueLine.entries).length≤L.length*4 :=
    flatMap_length_bound _ _ _ (fun a _=>by simp [PathCatalogueLine.entries])
  have sq : 4≤v^2 := Nat.pow_le_pow_left v2 2
  exact Nat.le_trans bound (Nat.mul_le_mul many sq)

end BHPT.AtomPrep.PinMerge
