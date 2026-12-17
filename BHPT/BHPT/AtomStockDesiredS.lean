module
public import BHPT.AtomStockColorBudget

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

structure SColorScale where
  stock : Rat
  leaf : Rat
  κ : Rat
  δ : Rat
  ε : Rat
  σ : Rat
  ρ : Rat
  ζ : Rat
  stock_le : stock≤1
  leaf_le : leaf≤stock
  κ0 : 0<κ
  δ0 : 0<δ
  ε0 : 0<ε
  σ0 : 0<σ
  ρ0 : 0≤ρ
  ζ0 : 0≤ζ
  term0 : 0<leaf-2*ε
  physicalRoom : 3*σ+ζ≤ε*δ
  slotRoom : κ/10+2*σ+ζ≤κ/2
  terminalPhysical : ρ≤(leaf-2*ε)*δ
  terminalSlot : ρ≤κ/20
  vacancyPhysical : ρ+ζ<δ
  vacancySlot : ρ+ζ<κ/2

structure SColorTargets (B : NativeBank v g) (C : SColorScale) where
  remainder : Fin v→Fin v→Rat
  pin : Fin g→Fin v→Rat
  ordinary : Fin g→Fin v→Rat
  terminal : Fin g→Fin v→Rat
  remainderRoom : ∀ x y,C.δ≤remainder x y ∧ remainder x y≤1
  pin_nonneg : ∀ i y,0≤pin i y
  ordinary_nonneg : ∀ i y,0≤ordinary i y
  terminal_nonneg : ∀ i y,0≤terminal i y
  combined : ∀ i y,pin i y+ordinary i y+terminal i y≤1-C.κ/2
  edgeCredit : ∀ k : Fin (Edge.complete v).length,
    nativePinMass B (.inl k)≤1-remainder (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high
  slotCredit : ∀ k : Fin (slotTable g v).length,
    nativePinMass B (.inr k)≤pin (slotTable g v)[k.val].1 (slotTable g v)[k.val].2

namespace SColorTargets
variable {B : NativeBank v g} {C : SColorScale} (T : SColorTargets B C)

def ideal (x y : Fin v) := T.remainder x y/C.stock

theorem stock_pos : 0<C.stock := by
  have a := C.term0
  have b := C.ε0
  have c := C.leaf_le
  grind

theorem ideal_floor (x y : Fin v) : C.δ≤T.ideal x y := by
  have p := stock_pos (C:=C)
  apply Rat.le_of_mul_le_mul_right _ p
  unfold ideal
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  have q := Rat.mul_le_mul_of_nonneg_left C.stock_le (Rat.le_of_lt C.δ0)
  rw [Rat.mul_one] at q
  exact Rat.le_trans q (T.remainderRoom x y).1

def physical (x y : Fin v) :=
  paletteRates ((C.stock-C.leaf+C.ε)*T.ideal x y) ((C.leaf-2*C.ε)*T.ideal x y) C.σ C.σ C.σ

def slots (i : Fin g) (y : Fin v) :=
  paletteRates (T.ordinary i y+C.κ/20) (T.terminal i y+C.κ/20) C.σ 0 C.σ

def want (u : NativePort v g) : Fin 5→Rat :=
  match u with
  | .inl k => T.physical (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high
  | .inr k => T.slots (slotTable g v)[k.val].1 (slotTable g v)[k.val].2

theorem want_nonnegative (u : NativePort v g) : ∀ c,0≤T.want u c := by
  cases u with
  | inl j =>
    apply palette_rates_nonneg
    · exact Rat.mul_nonneg (by have a := C.leaf_le; have b := C.ε0; grind)
        (Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor _ _))
    · exact Rat.mul_nonneg (Rat.le_of_lt C.term0)
        (Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor _ _))
    all_goals exact Rat.le_of_lt C.σ0
  | inr j =>
    apply palette_rates_nonneg
    · exact Rat.add_nonneg (T.ordinary_nonneg _ _)
        (Rat.le_of_lt (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))
    · exact Rat.add_nonneg (T.terminal_nonneg _ _)
        (Rat.le_of_lt (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))
    · exact Rat.le_of_lt C.σ0
    · exact Rat.le_refl
    · exact Rat.le_of_lt C.σ0

theorem terminal_floor (u : NativePort v g) : C.ρ≤T.want u 1 := by
  cases u with
  | inl k =>
    change C.ρ≤(C.leaf-2*C.ε)*T.ideal (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high
    exact Rat.le_trans C.terminalPhysical
      (Rat.mul_le_mul_of_nonneg_left (T.ideal_floor _ _) (Rat.le_of_lt C.term0))
  | inr k =>
    change C.ρ≤T.terminal (slotTable g v)[k.val].1 (slotTable g v)[k.val].2+C.κ/20
    have p := T.terminal_nonneg (slotTable g v)[k.val].1 (slotTable g v)[k.val].2
    have q := C.terminalSlot
    grind

theorem room (u : NativePort v g) :
    ((List.finRange 5).map (T.want u)).sum≤1-(1+C.ζ)*nativePinMass B u := by
  cases u with
  | inl k =>
    let e := (Edge.complete v)[k.val]
    let R := T.remainder e.low e.high
    let J := T.ideal e.low e.high
    have raw : nativePinMass B (.inl k)≤1-R := T.edgeCredit k
    have n := nativePinMass_nonnegative B (.inl k)
    have floor : C.δ≤J := T.ideal_floor _ _
    have price := Rat.mul_le_mul_of_nonneg_left floor (Rat.le_of_lt C.ε0)
    have s := C.physicalRoom
    have ir := T.remainderRoom e.low e.high
    have ui : nativePinMass B (.inl k)≤1 := by have a := ir.1; have b := C.δ0; grind
    have x := Rat.mul_le_mul_of_nonneg_left ui C.ζ0
    rw [Rat.mul_one] at x
    have eq : C.stock*J=R := by
      have t := stock_pos (C:=C)
      simp only [J,ideal,Rat.div_def]
      have p := Rat.mul_inv_cancel _ (Rat.ne_of_gt t)
      dsimp only [R]
      grind
    change ((List.finRange 5).map (paletteRates ((C.stock-C.leaf+C.ε)*J) ((C.leaf-2*C.ε)*J) C.σ C.σ C.σ)).sum≤_
    rw [palette_rates_sum]
    grind
  | inr k =>
    let i := (slotTable g v)[k.val].1
    let y := (slotTable g v)[k.val].2
    have raw : nativePinMass B (.inr k)≤T.pin i y := T.slotCredit k
    have n := nativePinMass_nonnegative B (.inr k)
    have ord := T.ordinary_nonneg i y
    have term := T.terminal_nonneg i y
    have budget := T.combined i y
    have slot := C.slotRoom
    have κp := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
    have ui : nativePinMass B (.inr k)≤1 := by grind
    have x := Rat.mul_le_mul_of_nonneg_left ui C.ζ0
    rw [Rat.mul_one] at x
    have κeq : C.κ/20+C.κ/20=C.κ/10 := by
      simp only [Rat.div_def]
      have h : (20:Rat)⁻¹+(20:Rat)⁻¹=(10:Rat)⁻¹ := by decide +kernel
      grind
    change ((List.finRange 5).map (paletteRates (T.ordinary i y+C.κ/20) (T.terminal i y+C.κ/20) C.σ 0 C.σ)).sum≤_
    rw [palette_rates_sum]
    grind

include T in
theorem keeps_vacant (u : NativePort v g) : C.ρ<1-(1+C.ζ)*nativePinMass B u := by
  cases u with
  | inl k =>
    have a := T.edgeCredit k
    have b := (T.remainderRoom (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high).1
    have d0 := C.δ0
    have h := C.vacancyPhysical
    have t : nativePinMass B (.inl k)≤1 := by grind
    have x := Rat.mul_le_mul_of_nonneg_left t C.ζ0
    rw [Rat.mul_one] at x
    grind
  | inr k =>
    let i := (slotTable g v)[k.val].1
    let y := (slotTable g v)[k.val].2
    have a : nativePinMass B (.inr k)≤T.pin i y := T.slotCredit k
    have b := T.combined i y
    have c := T.ordinary_nonneg i y
    have d := T.terminal_nonneg i y
    have κp := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
    have h := C.vacancySlot
    have t : nativePinMass B (.inr k)≤1 := by grind
    have x := Rat.mul_le_mul_of_nonneg_left t C.ζ0
    rw [Rat.mul_one] at x
    grind

/-- The actual native palette on every physical address and guest
slot. Its ideal is the exact dyadic preliminary mean for this
very bank, not an independently chosen vacancy. -/
def stock (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (u : NativePort v g) : ColorStock 5 :=
  preparedNativeColors B n (1-C.ρ) C.ζ u (by grind) (by have t := C.ρ0; grind)
    (by have t := C.ζ0; grind) scale 1 (T.want u) (T.room u)
      (by have p := T.keeps_vacant u; grind) (by have t := T.terminal_floor u; grind) (T.want_nonnegative u)

theorem physical_normal_positive (x y : Fin v) : 0<T.physical x y 0 := by
  change 0<(C.stock-C.leaf+C.ε)*T.ideal x y
  exact Rat.mul_pos (by have l := C.leaf_le; have e := C.ε0; grind)
    (by have a := T.ideal_floor x y; have d := C.δ0; grind)

theorem other_floors (x y : Fin v) (i : Fin g) :
    0<T.physical x y 2 ∧ 0<T.physical x y 3 ∧ 0<T.physical x y 4 ∧
    0<T.slots i y 0 ∧ 0<T.slots i y 2 ∧ 0<T.slots i y 4 := by
  change 0<C.σ ∧ 0<C.σ ∧ 0<C.σ ∧ 0<T.ordinary i y+C.κ/20 ∧ 0<C.σ ∧ 0<C.σ
  have t := T.ordinary_nonneg i y
  have q := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  exact ⟨C.σ0,C.σ0,C.σ0,by grind,C.σ0,C.σ0⟩

end SColorTargets

end BHPT.AtomPrep.PinMerge
