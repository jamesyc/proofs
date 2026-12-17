module
public import BHPT.PathChestLaunchPack

@[expose] public section

/-! D uses one common physical factor and one free-slot factor.
Only actual edges and available J0 slots are priced; task predicates
are not charged. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble NativeSplit Wire Engine

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {D : DBook I L G j q}

structure DVisible (D : DBook I L G j q)
    (price : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat) (ρ κ e : Rat) : Prop where
  edges : ∀ a∈G.edges, Near (price (physicalToken (DBook.keys j q).length a)) ρ e
  slots : ∀ i x,D.free i x=true →
    Near (price (freeSlotToken (DBook.keys j q).length (D.guest i) x)) κ e

def rowFactor (κ : Rat) : Role→Rat
  | .x | .y => κ
  | .z => 1

def DFactor (ρ κ : Rat) : Literal b j→Rat
  | .side _ | .cross _ _ => ρ
  | .mask _ _ => κ
  | .task _ => 1

theorem MenuPlan.slot_survival {v g r d k : Nat} {Δ : Rat}
    {S : Fin r→AtomTemplate v g} (M : MenuPlan S d k Δ) (i : Fin g) (x : Fin v) :
    M.τ ≤ remain M.T M.w (freeSlotToken r i x) := by
  have u := M.slack (freeSlotToken r i x) (fun a => (job_slot_distinct a i x).symm)
  unfold remain
  grind only

variable {Δ ρ κ e : Rat} (M : MenuPlan D.roster.templates 8 18 Δ)
    (visible : DVisible D (remain M.T M.w) ρ κ e)

include M visible in
theorem DVisible.physical (x : Fin (hostOrder b)) (y : Fin b→Fin (hostOrder b))
    (inj : ∀ {i k}, y i=y k → i=k) (i : Fin b) (h : AdjBit G x (y i)=true) :
    let u := value (remain M.T M.w) i (spoke m (DBook.keys j q).length x y inj)
    (0≤u ∧ u≤1) ∧ Near u ρ e := by
  have adj := (adjBit_true ..).mp h
  have ne := Graph.adj_ne adj
  simp only [value,spoke,line,dite_eq_left ne]
  exact ⟨⟨Rat.le_trans (Rat.le_of_lt M.τ0) (M.physical_survival _),M.remain_upper _⟩,
    visible.edges _ (Graph.mem_edge_of_adj ne adj)⟩

include M visible in
theorem DVisible.free (a : Fin j) (x : Fin (hostOrder b)) (u : D.free a x=true) :
    let v := remain M.T M.w (freeSlotToken (DBook.keys j q).length (D.guest a) x)
    (0≤v ∧ v≤1) ∧ Near v κ e :=
  ⟨⟨Rat.le_trans (Rat.le_of_lt M.τ0) (M.slot_survival _ _),M.remain_upper _⟩,visible.slots a x u⟩

include M visible in
theorem DVisible.wire (e0 : 0≤e) (i : Fin b) (x : Literal b j)
    (h : beforeBit L G D.pending (freeWalls D) x i=true) :
    let u := observedRate L (guestOwner D) (remain M.T M.w) i x
    (0≤u ∧ u≤1) ∧ Near u (DFactor ρ κ x) e := by
  cases x with
  | side p => exact DVisible.physical M visible _ _ (FStock.embed L p.plus).injective i h
  | cross x a =>
    cases a
    · exact DVisible.physical M visible _ _ L.left.injective i h
    · exact DVisible.physical M visible _ _ L.right.injective i h
  | mask a c =>
    rw [beforeBit,initial_mark] at h
    exact DVisible.free M visible a _ h
  | task _ => exact ⟨⟨show (0:Rat)≤1 by decide,Rat.le_refl⟩,(Near.refl 1).grow e0⟩

include M visible in
theorem DVisible.column (e0 : 0≤e) (i : Fin j) (x : Site b)
    (h : rowTerm L D.pending (freeWalls D) i x=true) :
    let u := value (remain M.T M.w) i (rowWire D x)
    (0≤u ∧ u≤1) ∧ Near u (rowFactor κ x.1) e := by
  obtain ⟨a,x⟩ := x
  cases a
  case z => exact ⟨⟨show (0:Rat)≤1 by decide,Rat.le_refl⟩,(Near.refl 1).grow e0⟩
  all_goals
    simp only [rowTerm,initial_mark] at h
    exact DVisible.free M visible i _ h

end BHPT.PathCase.StageG
