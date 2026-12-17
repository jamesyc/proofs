module
public import BHPT.AtomStockPaintP

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g : Nat}

def PColorScale.reserve (C : PColorScale) := C.path-2*C.slack
def PColorScale.jointFloor (C : PColorScale) : Rat :=
  min (C.δ/2) (min (C.κ/20) C.σ)

theorem PColorScale.joint_floor (C : PColorScale) :
    0<C.jointFloor ∧ C.jointFloor≤C.δ/2 ∧ C.jointFloor≤C.κ/20 ∧ C.jointFloor≤C.σ := by
  have a := Rat.mul_pos C.δ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have b := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have c := C.σ0
  unfold PColorScale.jointFloor
  rw [Rat.min_def,Rat.min_def]
  split
  · split <;> grind
  · split <;> grind

theorem PColorScale.keeps (C : PColorScale) :
    0<C.physicalKeep ∧ C.physicalKeep≤1 ∧ 0<C.slotKeep ∧ C.slotKeep≤1 := by
  unfold PColorScale.physicalKeep PColorScale.slotKeep
  exact ⟨C.leftKeep_pos,by have h := C.q0; grind,C.rightKeep_pos,by have h := C.r0; grind⟩

theorem PColorScale.reserve_range (C : PColorScale) : 0<C.reserve ∧ C.reserve<1 := by
  have k := C.leftKeep_pos
  unfold PColorScale.reserve
  exact ⟨C.q0,by grind⟩

/-- Keep rates, raw reserve, and all five palette prices are
determined by rational arithmetic before any tape is exposed. -/
def PColorScale.choose (p a ρ δ κ z : Rat)
    (a0 : 0<a) (pos : 2*a<p) (pmax : p≤δ/2) (δ1 : δ≤1)
    (ρ0 : 0≤ρ) (ρmax : ρ≤κ/4) (κ0 : 0<κ) (κ1 : κ≤1)
    (z0 : 0≤z) (z1 : z≤1) : PColorScale := by
  let σ := min (a/10) (κ/1000)
  let ζ := σ*z
  have ap := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<10))
  have kp := Rat.mul_pos κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<1000))
  have sb : 0<σ ∧ σ≤a/10 ∧ σ≤κ/1000 := by
    unfold σ
    rw [Rat.min_def]
    split <;> grind
  have zz := Rat.mul_nonneg (Rat.le_of_lt sb.1) z0
  have sz := Rat.mul_le_mul_of_nonneg_left z1 (Rat.le_of_lt sb.1)
  rw [Rat.mul_one] at sz
  have δ0 : 0<δ := by simp only [Rat.div_def] at pmax; grind
  refine ⟨p,a,ρ,δ,κ,σ,ζ,δ0,κ0,sb.1,zz,by grind,ρ0,pmax,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Rat.div_def] at sb pmax ρmax ⊢
  all_goals grind

namespace PColorTargets
variable {B : NativeBank v g} {C : PColorScale} (T : PColorTargets B C)

def fromRoster {H : List (HubPlacement v g)} {n A : Nat} {δ M : Rat}
    (order : v=2*n+1) (v0 : 0<v) (n0 : 0<n) (δ0 : 0<δ)
    (J : RosterJointBook H n A δ M (rosterLoadProfile H n v0))
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (r : Nat)
    (B : NativeBank v g)
    (all : B.lines=(rosterPins H (actualPinMask H old sk J.pin.exceptional r)).map RosterPin.line)
    (mass : ∀ a∈rosterPins H (actualPinMask H old sk J.pin.exceptional r),B.mass a.line=rosterBase J.pin.O a.hub a.tip)
    (C : PColorScale) (rem : C.δ≤δ)
    (F : Fin g→Fin v→Rat) (f0 : ∀ i y,0≤F i y)
    (rows : ∀ i y,nativePinMass B (guestSlotPort i y)+F i y≤1-C.κ/2) :
    PColorTargets B C where
  remainder := J.residual
  ordinary := F
  remainderRoom x y := ⟨Rat.le_trans rem (J.reserve x y).1,(J.reserve x y).2⟩
  ordinary_nonneg := f0
  combined := rows
  edgeCredit k := by
    rw [←physical_port_recover k]
    exact roster_physical_remainder H n order v0 n0 J δ0 old sk r B all mass _

theorem anchor_shadow_and_direct (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat) :
    let A := T.anchorPaint n scale slotsOK edgesOK base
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

theorem ink_supply (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    {home : Fin g→Fin v→Prop} {r : Nat} (G : BulkGround home r) :
    InkSupply (T.bulkPaint n scale) SColorScale.ink G C.jointFloor := by
  obtain ⟨_,ord,slot,other⟩ := C.joint_floor
  refine ⟨?_,?_⟩
  · intro i y _ a yes
    rw [T.color_density,T.slot_colors]
    rcases yes with rfl|rfl
    · change C.jointFloor≤T.ordinary i y+C.κ/20
      have p := T.ordinary_nonneg i y
      grind
    · exact other
  · intro x y _ ne a yes
    rw [T.color_density,T.physical_colors]
    rcases yes with rfl|rfl|rfl
    · exact Rat.le_trans ord (T.normal_edge_floor _ _)
    · exact other
    · exact other

end PColorTargets

theorem actual_bank_from_joint_shore {H : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList [] R H) (n : Nat) (order : v=2*n+1)
    (guest : ∀ i,guestPinLoad H i≤n) (δ ρE ρS ζ : Rat) (δ0 : 0<δ) (δ1 : δ≤1)
    (e0 : 0≤ρE) (eδ : 8*ρE≤δ/2) (s0 : 0≤ρS) (sδ : 8*ρS≤δ/2) (ζ0 : 0≤ζ) (ζδ : 8*ζ≤δ/2)
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (r A : Nat)
    {C : Rat} (S : RosterDensity H n A δ C) :
    let M := actualPinMask H old skeleton S.exceptional r
    ∃ P : NativeBank v g,
      P.named (rosterHome H) ∧ P.lines.Nodup ∧ P.lines=(rosterPins H M).map RosterPin.line ∧
      P.scale=inflationPair (1-ρE) (1-ρS) ζ ∧
      ∀ a∈rosterPins H M,P.mass a.line=rosterBase S.O a.hub a.tip := by
  apply actual_roster_protected_bank_shore n order H R run guest old skeleton S.exceptional r S.O δ ρE ρS ζ
    (Rat.le_of_lt δ0) δ1 e0 eδ s0 sδ ζ0 ζδ
  · intro h hh y included
    have safe : ¬(h.site∈S.exceptional ∧ y∈S.exceptional) := by
      rintro ⟨a,b⟩
      have no := actual_pin_mask_exception H old skeleton S.exceptional r hh a b
      rw [no] at included
      contradiction
    have w := S.site_range h.site y safe
    exact ⟨Rat.le_trans (Rat.le_of_lt δ0) w.1,w.2⟩
  · intro x y _ safe
    exact ⟨Rat.le_trans (Rat.le_of_lt δ0) (S.site_range x y safe).1,
      Rat.le_trans (Rat.le_of_lt δ0) (S.site_range y x (fun h => safe ⟨h.2,h.1⟩)).1,S.residual x y⟩

end BHPT.AtomPrep.PinMerge
