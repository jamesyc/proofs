module
public import BHPT.AtomStockPaintS

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

def SColorScale.chi (κ δ lam0 : Rat) : Rat :=
  min κ (lam0*δ)/100

def SColorScale.sigma (κ δ ε : Rat) : Rat :=
  min (ε*δ) κ/100

private theorem rat_min_info (x y : Rat) : min x y≤x ∧ min x y≤y := by
  rw [Rat.min_def]
  split <;> grind

private theorem rat_min_pos (x y : Rat) (x0 : 0<x) (y0 : 0<y) : 0<min x y := by
  rw [Rat.min_def]
  split <;> assumption

/-- Explicit compatible color hierarchy. The original protection
χ depends on the terminal lower stock lam₋, never on the later
precision ε. All subsequent shrinkage is arithmetic. -/
def SColorScale.choose (S lam lam0 κ δ ε z : Rat)
    (lam0p : 0<lam0) (low : lam0≤lam) (quota : lam≤S) (S1 : S≤1)
    (κ0 : 0<κ) (_κ1 : κ≤1) (δ0 : 0<δ) (_δ1 : δ≤1)
    (ε0 : 0<ε) (εcap : ε≤lam0/10) (zp : 0≤z) (z1 : z≤1) :
    SColorScale := by
  let ρ := SColorScale.chi κ δ lam0
  let σ := SColorScale.sigma κ δ ε
  let ζ := σ*z
  have hundred := Rat.inv_pos.mpr (by decide : (0:Rat)<100)
  have ten := Rat.inv_pos.mpr (by decide : (0:Rat)<10)
  have ρp : 0<ρ := Rat.mul_pos (rat_min_pos _ _ κ0 (Rat.mul_pos lam0p δ0)) hundred
  have σp : 0<σ := Rat.mul_pos (rat_min_pos _ _ (Rat.mul_pos ε0 δ0) κ0) hundred
  have ζ0 : 0≤ζ := Rat.mul_nonneg (Rat.le_of_lt σp) zp
  have zs : ζ≤σ := by
    have t := Rat.mul_le_mul_of_nonneg_left z1 (Rat.le_of_lt σp)
    rwa [Rat.mul_one] at t
  have H := Rat.le_of_lt hundred
  have ρk : ρ≤κ/100 := Rat.mul_le_mul_of_nonneg_right (rat_min_info κ (lam0*δ)).1 H
  have ρd : ρ≤lam0*δ/100 := Rat.mul_le_mul_of_nonneg_right (rat_min_info κ (lam0*δ)).2 H
  have σk : σ≤κ/100 := Rat.mul_le_mul_of_nonneg_right (rat_min_info (ε*δ) κ).2 H
  have σd : σ≤ε*δ/100 := Rat.mul_le_mul_of_nonneg_right (rat_min_info (ε*δ) κ).1 H
  have lam01 := Rat.le_trans low (Rat.le_trans quota S1)
  have lamd := Rat.mul_le_mul_of_nonneg_right lam01 (Rat.le_of_lt δ0)
  rw [Rat.one_mul] at lamd
  have ep := Rat.mul_le_mul_of_nonneg_right εcap (Rat.le_of_lt δ0)
  have tenOne : (1:Rat)/10≤1 := by decide +kernel
  have ε1 : ε≤1 := by
    have h := Rat.mul_le_mul_of_nonneg_right lam01 (Rat.le_of_lt ten)
    simp only [Rat.div_def,Rat.one_mul] at εcap h tenOne
    exact Rat.le_trans (Rat.le_trans εcap h) tenOne
  have εd := Rat.mul_le_mul_of_nonneg_right ε1 (Rat.le_of_lt δ0)
  rw [Rat.one_mul] at εd
  have ltTerm : 0<lam-2*ε := by
    have t : (2:Rat)*(10:Rat)⁻¹=1/5 := by decide +kernel
    have s : (1:Rat)/5<1 := by decide +kernel
    simp only [Rat.div_def] at εcap s
    grind
  have pot := Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt δ0)
  refine ⟨S,lam,κ,δ,ε,σ,ρ,ζ,S1,quota,κ0,δ0,ε0,σp,Rat.le_of_lt ρp,ζ0,ltTerm,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Rat.div_def] at ρk ρd σk σd ep εcap ⊢
  all_goals grind

theorem SColorScale.choose_protect (S lam lam0 κ δ ε z : Rat)
    (lam0p : 0<lam0) (low : lam0≤lam) (quota : lam≤S) (S1 : S≤1)
    (κ0 : 0<κ) (κ1 : κ≤1) (δ0 : 0<δ) (δ1 : δ≤1)
    (ε0 : 0<ε) (εcap : ε≤lam0/10) (zp : 0≤z) (z1 : z≤1) :
    (SColorScale.choose S lam lam0 κ δ ε z lam0p low quota S1 κ0 κ1 δ0 δ1 ε0 εcap zp z1).ρ<1 := by
  change SColorScale.chi κ δ lam0<1
  have t := Rat.mul_le_mul_of_nonneg_right (rat_min_info κ (lam0*δ)).1
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<100)))
  have u := Rat.mul_le_mul_of_nonneg_right κ1
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<100)))
  simp only [Rat.one_mul] at u
  have s : (100:Rat)⁻¹<1 := by decide +kernel
  unfold SColorScale.chi
  simp only [Rat.div_def]
  grind

theorem physical_port_recover (k : Fin (Edge.complete v).length) :
    physicalPort (g:=g) (Edge.complete v)[k.val]=.inl k := by
  apply literal_port_inj
  rw [physical_port_literal]
  rfl

theorem slot_port_recover (k : Fin (slotTable g v).length) :
    guestSlotPort (slotTable g v)[k.val].1 (slotTable g v)[k.val].2=.inr k := by
  apply literal_port_inj
  rw [guest_slot_literal]
  rfl

def SColorTargets.fromRoster {H : List (HubPlacement v g)} {n A : Nat} {δ L : Rat}
    (order : v=2*n+1) (v0 : 0<v) (n0 : 0<n) (δ0 : 0<δ)
    (J : RosterJointBook H n A δ L (rosterLoadProfile H n v0))
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (r : Nat)
    (B : NativeBank v g)
    (all : B.lines=(rosterPins H (actualPinMask H old sk J.pin.exceptional r)).map RosterPin.line)
    (mass : ∀ a∈rosterPins H (actualPinMask H old sk J.pin.exceptional r),B.mass a.line=rosterBase J.pin.O a.hub a.tip)
    (C : SColorScale) (rem : C.δ≤δ)
    (F T : Fin g→Fin v→Rat) (f0 : ∀ i y,0≤F i y) (t0 : ∀ i y,0≤T i y)
    (rows : ∀ i y,nativePinMass B (guestSlotPort i y)+F i y+T i y≤1-C.κ/2) :
    SColorTargets B C where
  remainder := J.residual
  pin i y := nativePinMass B (guestSlotPort i y)
  ordinary := F
  terminal := T
  remainderRoom x y := ⟨Rat.le_trans rem (J.reserve x y).1,(J.reserve x y).2⟩
  pin_nonneg i y := nativePinMass_nonnegative B (guestSlotPort i y)
  ordinary_nonneg := f0
  terminal_nonneg := t0
  combined := rows
  edgeCredit k := by
    rw [←physical_port_recover k]
    exact roster_physical_remainder H n order v0 n0 J δ0 old sk r B all mass _
  slotCredit k := by rw [slot_port_recover]; exact Rat.le_refl

end BHPT.AtomPrep.PinMerge
