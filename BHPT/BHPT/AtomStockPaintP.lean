module
public import BHPT.AtomRosterBankShore
public import BHPT.AtomStockPaintS
public import BHPT.AtomStockChooseS
public import BHPT.AtomColorForecastShore

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

/-- Broad slot protection can be larger than the physical reserve.
The actual raw slot bit is subsequently thinned; all color prices
only need to afford the broad protection once. -/
structure PColorScale where
  path : Rat
  slack : Rat
  broad : Rat
  δ : Rat
  κ : Rat
  σ : Rat
  ζ : Rat
  δ0 : 0<δ
  κ0 : 0<κ
  σ0 : 0<σ
  ζ0 : 0≤ζ
  q0 : 0<path-2*slack
  r0 : 0≤broad
  margin : path≤δ/2
  physicalRoom : 3*σ+ζ≤slack
  slotRoom : κ/20+2*σ+broad+ζ≤κ/2
  edgeVacant : path-2*slack+ζ<δ
  slotVacant : broad+ζ<κ/2
  leftKeep_pos : 0<1-(path-2*slack)
  rightKeep_pos : 0<1-broad

def PColorScale.physicalKeep (C : PColorScale) := 1-(C.path-2*C.slack)
def PColorScale.slotKeep (C : PColorScale) := 1-C.broad
def PColorScale.rate (C : PColorScale) : NativePort v g→Rat := shoreKeep C.physicalKeep C.slotKeep

structure PColorTargets (B : NativeBank v g) (C : PColorScale) where
  remainder : Fin v→Fin v→Rat
  ordinary : Fin g→Fin v→Rat
  remainderRoom : ∀ x y,C.δ≤remainder x y ∧ remainder x y≤1
  ordinary_nonneg : ∀ i y,0≤ordinary i y
  combined : ∀ i y,nativePinMass B (guestSlotPort i y)+ordinary i y≤1-C.κ/2
  edgeCredit : ∀ k : Fin (Edge.complete v).length,
    nativePinMass B (.inl k)≤1-remainder (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high

namespace PColorTargets
variable {B : NativeBank v g} {C : PColorScale} (T : PColorTargets B C)

def physical (x y : Fin v) :=
  paletteRates (T.remainder x y-C.path+C.slack) (C.path-2*C.slack) C.σ C.σ C.σ

def slots (i : Fin g) (y : Fin v) :=
  paletteRates (T.ordinary i y+C.κ/20) C.broad C.σ 0 C.σ

def want (u : NativePort v g) : Fin 5→Rat :=
  match u with
  | .inl k => T.physical (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high
  | .inr k => T.slots (slotTable g v)[k.val].1 (slotTable g v)[k.val].2

theorem normal_edge_floor (x y : Fin v) : C.δ/2≤T.remainder x y-C.path+C.slack := by
  have h := (T.remainderRoom x y).1
  have p := C.margin
  have s := C.physicalRoom
  have sq := Rat.mul_nonneg (by decide : (0:Rat)≤3) (Rat.le_of_lt C.σ0)
  have z := C.ζ0
  have e := Rat.div_mul_cancel (a:=C.δ) (by decide : (2:Rat)≠0)
  grind

theorem want_nonnegative (u : NativePort v g) : ∀ c,0≤T.want u c := by
  cases u with
  | inl j =>
    apply palette_rates_nonneg
    · exact Rat.le_trans (Rat.le_of_lt (Rat.mul_pos C.δ0 (Rat.inv_pos.mpr (by decide)))) (T.normal_edge_floor _ _)
    · exact Rat.le_of_lt C.q0
    all_goals exact Rat.le_of_lt C.σ0
  | inr j =>
    apply palette_rates_nonneg
    · exact Rat.add_nonneg (T.ordinary_nonneg _ _)
        (Rat.le_of_lt (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))
    · exact C.r0
    · exact Rat.le_of_lt C.σ0
    · exact Rat.le_refl
    · exact Rat.le_of_lt C.σ0

theorem physical_colors (e : Edge v) : T.want (physicalPort (g:=g) e)=T.physical e.low e.high := by
  let k := indexIn (Edge.complete v) e (Edge.mem_complete e)
  have p : (Edge.complete v)[k.val]=e := index_lookup _ _ _
  unfold PColorTargets.want
  change T.physical (Edge.complete v)[k.val].low (Edge.complete v)[k.val].high=_
  rw [p]

theorem slot_colors (i : Fin g) (y : Fin v) : T.want (guestSlotPort i y)=T.slots i y := by
  let k := indexIn (slotTable g v) (i,y) (slot_in_table i y)
  have e : (slotTable g v)[k.val]=(i,y) := index_lookup _ _ _
  unfold PColorTargets.want
  change T.slots (slotTable g v)[k.val].1 (slotTable g v)[k.val].2=_
  rw [e]

theorem terminal_exact (u : NativePort v g) : T.want u 1=1-C.rate u := by
  cases u
  · change C.path-2*C.slack=1-(1-(C.path-2*C.slack))
    grind
  · change C.broad=1-(1-C.broad)
    grind

theorem room (u : NativePort v g) :
    ((List.finRange 5).map (T.want u)).sum≤1-(1+C.ζ)*nativePinMass B u := by
  cases u with
  | inl k =>
    let e := (Edge.complete v)[k.val]
    let R := T.remainder e.low e.high
    have raw : nativePinMass B (.inl k)≤1-R := T.edgeCredit k
    have ir := (T.remainderRoom e.low e.high).1
    have d0 := C.δ0
    have s := C.physicalRoom
    have ui : nativePinMass B (.inl k)≤1 := by grind
    have x := Rat.mul_le_mul_of_nonneg_left ui C.ζ0
    rw [Rat.mul_one] at x
    change ((List.finRange 5).map (paletteRates (R-C.path+C.slack) (C.path-2*C.slack) C.σ C.σ C.σ)).sum≤_
    rw [palette_rates_sum]
    grind
  | inr k =>
    let i := (slotTable g v)[k.val].1
    let y := (slotTable g v)[k.val].2
    have raw := T.combined i y
    rw [slot_port_recover k] at raw
    have ord := T.ordinary_nonneg i y
    have slot := C.slotRoom
    have κp := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
    have ui : nativePinMass B (.inr k)≤1 := by grind
    have x := Rat.mul_le_mul_of_nonneg_left ui C.ζ0
    rw [Rat.mul_one] at x
    change ((List.finRange 5).map (paletteRates (T.ordinary i y+C.κ/20) C.broad C.σ 0 C.σ)).sum≤_
    rw [palette_rates_sum]
    grind

include T in
theorem vacant (u : NativePort v g) : 1-C.rate u<1-(1+C.ζ)*nativePinMass B u := by
  cases u with
  | inl k =>
    let e := (Edge.complete v)[k.val]
    have raw : nativePinMass B (.inl k)≤1-T.remainder e.low e.high := T.edgeCredit k
    have ir := (T.remainderRoom e.low e.high).1
    have d0 := C.δ0
    have p := C.edgeVacant
    have ui : nativePinMass B (.inl k)≤1 := by grind
    have x := Rat.mul_le_mul_of_nonneg_left ui C.ζ0
    rw [Rat.mul_one] at x
    change 1-(1-(C.path-2*C.slack))<_
    grind
  | inr k =>
    let i := (slotTable g v)[k.val].1
    let y := (slotTable g v)[k.val].2
    have raw := T.combined i y
    rw [slot_port_recover k] at raw
    have ord := T.ordinary_nonneg i y
    have vac := C.slotVacant
    have κp := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
    have ui : nativePinMass B (.inr k)≤1 := by grind
    have x := Rat.mul_le_mul_of_nonneg_left ui C.ζ0
    rw [Rat.mul_one] at x
    change 1-(1-C.broad)<_
    grind

def stock (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (u : NativePort v g) : ColorStock 5 :=
  preparedNativeColorsShore B n C.physicalKeep C.slotKeep C.ζ u
    C.leftKeep_pos (by have h := C.q0; unfold PColorScale.physicalKeep; grind)
    C.rightKeep_pos (by have h := C.r0; unfold PColorScale.slotKeep; grind)
    (by have h := C.ζ0; grind) scale 1 (T.want u) (T.room u) (T.vacant u)
    (by rw [T.terminal_exact]; exact Rat.le_refl) (T.want_nonnegative u)

def bulkPaint (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ) : BulkPaint v g 5 :=
  ⟨B,n,T.stock n scale,C.rate⟩

def anchorPaint (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat) : NativeAnchorPaint v g 5 :=
  ⟨T.stock n scale,slotsOK,edgesOK,2,2,base,fun _ _ => C.σ⁻¹,fun _ => C.σ⁻¹⟩

theorem color_density (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (u : NativePort v g) (c : Fin 5) :
    (T.bulkPaint n scale).density (u,c)=T.want u c :=
  prepared_color_raw_mean_shore B n C.physicalKeep C.slotKeep u (T.stock n scale u) rfl rfl c

end PColorTargets
end BHPT.AtomPrep.PinMerge
