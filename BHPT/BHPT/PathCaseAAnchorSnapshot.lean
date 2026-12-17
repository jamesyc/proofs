module
public import BHPT.PathCaseAPaintP3
public import BHPT.PhysicalPrimaryColor
public import BHPT.PhysicalSnapshot
public import BHPT.SolStaticAnchorLoss

@[expose] public section

/-! The native P anchor stock is the exact P3 bank, using distinct
edge and slot protection rates. The color read is not redrawn. -/
namespace BHPT.AtomPrep.PinMerge.PColorTargets
open Coins Nibble PinColor
variable {v g : Nat} {B : NativeBank v g} {C : PColorScale}
    (T : PColorTargets B C) (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat)

def anchorFloor (C : PColorScale) : Rat := if C.σ≤C.δ/2 then C.σ else C.δ/2

theorem anchor_floor_pos : 0<anchorFloor C := by
  unfold anchorFloor
  have e := C.σ0
  have f := Rat.mul_pos C.δ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  split <;> assumption

theorem path_anchor_spokes (v0 : 0<v) (mass : ∀ y,0≤base y ∧ base y≤2) :
    BulkSpokes (T.anchorPaint n scale slotsOK edgesOK base) SColorScale.ink.ordinaryEdge
      (2+(anchorFloor C)⁻¹) (anchorFloor C) := by
  have pos := anchor_floor_pos (C:=C)
  have i := Rat.inv_pos.mpr pos
  have σ : anchorFloor C≤C.σ := by unfold anchorFloor; split <;> grind
  have δ : anchorFloor C≤C.δ/2 := by unfold anchorFloor; split <;> grind
  refine ⟨v0,by grind,pos,by grind,?_,?_,?_,?_⟩
  · intro y
    have x := mass y
    change Box (base y) _
    exact ⟨by grind,by grind⟩
  · intro j y _
    change anchorFloor C≤T.want (guestSlotPort j y) 2
    rw [T.slot_colors]
    exact σ
  · intro e _
    change anchorFloor C≤T.want (physicalPort e) 2
    rw [T.physical_colors]
    exact σ
  · intro e _
    change anchorFloor C≤T.want (physicalPort e) 0
    rw [T.physical_colors]
    exact Rat.le_trans δ (T.normal_edge_floor e.low e.high)

noncomputable def pathAnchorSnapshot (v0 : 0<v) (mass : ∀ y,0≤base y ∧ base y≤2) :
    BulkSnapshot (T.bulkPaint n scale) (T.anchorPaint n scale slotsOK edgesOK base)
      SColorScale.ink.ordinaryEdge C.physicalKeep (2+(anchorFloor C)⁻¹) (anchorFloor C) where
  rate := T.path_anchor_spokes n scale slotsOK edgesOK base v0 mass
  stocks := rfl
  slotKeep := C.slotKeep
  keep := rfl
  prepared _ := rfl
  prot _ := rfl
  base y := (mass y).1

section Blocked
open AtomDecomposition
variable {K : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)

noncomputable def pathActualAnchor :=
  (T.anchorPaint n scale (TipBook.Tape.guestOpen X) (fun _=>true) base).blockSkeleton
    X.occupied X.skeletonEdges

noncomputable def pathActualSnapshot (v0 : 0<v) (mass : ∀ y,0≤base y ∧ base y≤2) :
    BulkSnapshot (T.bulkPaint n scale) (T.pathActualAnchor n scale base X)
      SColorScale.ink.ordinaryEdge C.physicalKeep (2+(anchorFloor C)⁻¹) (anchorFloor C) :=
  T.pathAnchorSnapshot n scale
    (fun i y=>TipBook.Tape.guestOpen X i y && decide (y∉X.occupied i))
    (fun e=>true && decide (e∉X.skeletonEdges)) base v0 mass

theorem path_anchor_far {d : Nat} (rad : d≤X.bound.radius)
    (i : Fin g) (y : Fin v)
    (active : (T.pathActualAnchor n scale base X).staticSlot i y=true) :
    ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl y) := by
  have clear : y∉bulkBallHosts (rosterHome X.hub) X.bound.radius (.inr i) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp active).1
  exact fun near=>clear (in_bulk_ball.mpr (radius_widen rad near))

theorem path_anchor_slot_loss (i : Fin g) :
    anchorReject ((T.pathActualAnchor n scale base X).staticSlot i)≤
      (X.occupied i).length+(X.bound.fixedDegree+1)^X.bound.radius := by
  apply Nat.le_trans _ (Nat.add_le_add_left (bulk_ball_cap _ _ X.bound.fixedRoom (.inr i)) _)
  rw [←List.length_append]
  unfold anchorReject
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro y m
  have dead := (List.mem_filter.mp m).2
  by_cases used : y∈X.occupied i
  · exact List.mem_append_left _ used
  apply List.mem_append_right
  apply Classical.byContradiction
  intro miss
  simp [pathActualAnchor,NativeAnchorPaint.blockSkeleton,anchorPaint,TipBook.Tape.guestOpen,miss,used] at dead

theorem path_anchor_active (r : Nat) (x y : Fin v)
    (live : y∉(X.scaffoldPalette.ground X.hub r).banned (.inl x)) :
    (T.pathActualAnchor n scale base X).queryEdge x y=true := by
  have xy : x≠y := by
    rintro rfl
    exact live ((X.scaffoldPalette.ground X.hub r).inside _ _ (radius_self _ _ _))
  have clear : Edge.ofDistinct x y xy ∉ X.skeletonEdges := by
    intro m
    have h := X.edge_in_scaffold_palette _ m
    apply live
    apply List.mem_append_right
    unfold Edge.low Edge.high Edge.ofDistinct at h
    split at h
    · exact h
    · exact X.scaffoldPalette.symmetric x y h
  change (if e : x≠y then true && decide (Edge.ofDistinct x y e ∉ X.skeletonEdges) else false)=true
  rw [dite_eq_left xy,decide_eq_true clear]
  rfl

theorem path_anchor_edge_loss (z : Fin v) (b : Nat)
    (count : (oldNeighbors X.skeletonEdges z).length≤b) :
    anchorReject ((T.pathActualAnchor n scale base X).queryEdge z)≤b+1 :=
  Nat.le_trans ((T.anchorPaint n scale (TipBook.Tape.guestOpen X) (fun _=>true) base).static_edge_loss
    X.occupied X.skeletonEdges (fun _=>rfl) z) (Nat.succ_le_succ count)

theorem path_anchor_dark_loss (z : Fin v) :
    (Expansion.dark (T.pathActualAnchor n scale base X) z).length≤
      (X.bound.fixedDegree+1)^X.bound.radius+X.columnCap := by
  apply Nat.le_trans _ (Nat.add_le_add (near_guests_cap X.hub X.bound.radius _
    (.inl z) X.bound.fixedRoom) (X.occupied_at z))
  rw [←List.length_append]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro i m
  have dead := (List.mem_filter.mp m).2
  by_cases used : z∈X.occupied i
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true used⟩)
  apply List.mem_append_left
  apply near_guests_mem
  apply radius_reverse (hub_incidence_symm _)
  apply in_bulk_ball.mp
  apply Classical.byContradiction
  intro miss
  simp [pathActualAnchor,NativeAnchorPaint.blockSkeleton,anchorPaint,TipBook.Tape.guestOpen,miss,used] at dead

end Blocked

end BHPT.AtomPrep.PinMerge.PColorTargets
