module
public import BHPT.AtomStockDesiredS
public import BHPT.AtomBulkFinishMenu

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g : Nat}

def SColorScale.jointFloor (C : SColorScale) : Rat :=
  min (C.ε*C.δ) (min (C.κ/20) C.σ)

theorem SColorScale.joint_floor (C : SColorScale) :
    0<C.jointFloor ∧ C.jointFloor≤C.ε*C.δ ∧ C.jointFloor≤C.κ/20 ∧ C.jointFloor≤C.σ := by
  have a := Rat.mul_pos C.ε0 C.δ0
  have b := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have c := C.σ0
  unfold SColorScale.jointFloor
  rw [Rat.min_def,Rat.min_def]
  split
  · split <;> grind
  · split <;> grind

def SColorScale.ink : BulkInk 5 where
  ordinarySlot := 0
  ordinaryEdge := 0
  secondary := 3
  backupSlot := 4
  backupEdge := 4
  fresh := by decide
  paid := by decide
  direct := by decide

namespace SColorTargets
variable {B : NativeBank v g} {C : SColorScale} (T : SColorTargets B C)

def bulkPaint (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1) :
    BulkPaint v g 5 :=
  ⟨B,n,T.stock n scale protect,fun _ => 1-C.ρ⟩

def anchorPaint (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat) :
    NativeAnchorPaint v g 5 :=
  ⟨T.stock n scale protect,slotsOK,edgesOK,2,2,base,fun _ _ => C.σ⁻¹,fun _ => C.σ⁻¹⟩

theorem exact_color_density (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (u : NativePort v g) (c : Fin 5) :
    (T.bulkPaint n scale protect).density (u,c)=T.want u c :=
  prepared_color_raw_mean B n (1-C.ρ) u (T.stock n scale protect u) rfl rfl c

theorem slot_colors (i : Fin g) (y : Fin v) : T.want (guestSlotPort i y)=T.slots i y := by
  let k := indexIn (slotTable g v) (i,y) (slot_in_table i y)
  have e : (slotTable g v)[k.val]=(i,y) := index_lookup _ _ _
  unfold SColorTargets.want
  change T.slots (slotTable g v)[k.val].1 (slotTable g v)[k.val].2=_
  rw [e]

theorem physical_colors (e : Edge v) : T.want (physicalPort (g:=g) e)=T.physical e.low e.high := by
  let k := indexIn (Edge.complete v) e (Edge.mem_complete e)
  have p : (Edge.complete v)[k.val]=e := index_lookup _ _ _
  unfold SColorTargets.want
  change T.physical (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high=_
  rw [p]

theorem ink_supply (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    {home : Fin g→Fin v→Prop} {r : Nat} (G : BulkGround home r) :
    InkSupply (T.bulkPaint n scale protect) SColorScale.ink G C.jointFloor := by
  obtain ⟨_,ord,slot,other⟩ := C.joint_floor
  refine ⟨?_,?_⟩
  · intro i y _ a yes
    rw [T.exact_color_density,T.slot_colors]
    rcases yes with rfl|rfl
    · change C.jointFloor≤T.ordinary i y+C.κ/20
      have p := T.ordinary_nonneg i y
      grind
    · exact other
  · intro x y _ ne a yes
    rw [T.exact_color_density,T.physical_colors]
    rcases yes with rfl|rfl|rfl
    · let e := Edge.ofDistinct x y ne
      change C.jointFloor≤(C.stock-C.leaf+C.ε)*T.ideal e.low e.high
      have p := Rat.mul_le_mul_of_nonneg_left (T.ideal_floor e.low e.high) (Rat.le_of_lt C.ε0)
      have q := Rat.mul_le_mul_of_nonneg_right (show C.ε≤C.stock-C.leaf+C.ε by have t := C.leaf_le; grind)
        (Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor e.low e.high))
      exact Rat.le_trans (Rat.le_trans ord p) q
    · exact other
    · exact other

theorem anchor_shadow_and_direct (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat) :
    let A := T.anchorPaint n scale protect slotsOK edgesOK base
    (∀ i y,C.jointFloor≤(A.stock (guestSlotPort i y)).wanted A.slotColor) ∧
      (∀ e,C.jointFloor≤(A.stock (physicalPort e)).wanted A.directColor) := by
  intro A
  have f := C.joint_floor.2.2.2
  exact ⟨fun i y => by
    change C.jointFloor≤T.want (guestSlotPort i y) 2
    rw [T.slot_colors]
    exact f,
    fun e => by
    change C.jointFloor≤T.want (physicalPort e) 2
    rw [T.physical_colors]
    exact f⟩

end SColorTargets
end BHPT.AtomPrep.PinMerge
