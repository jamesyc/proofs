module
public import BHPT.AtomRosterJointActual
public import BHPT.AtomAnchorDyadicColors

@[expose] public section

/-! The continuous remaining edge/slot credit is attached to the
same physical-address bank used by the finite dyadic pin process.
The protected color is paid before any shadow slot is exposed. -/
namespace BHPT.AtomPrep.PinMerge

open Binary Coins Nibble PinColor
variable {v g : Nat}

theorem nativePinMass_actual (B : NativeBank v g)
    (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (W : HubPlacement v g→Fin v→Rat)
    (all : B.lines=(rosterPins H M).map RosterPin.line)
    (w : ∀ a∈rosterPins H M,B.mass a.line=W a.hub a.tip) (u : NativePort v g) :
    nativePinMass B u=rosterPortMass H M W u := by
  unfold nativePinMass
  rw [sum_filter_as_ite,all,List.map_map]
  unfold rosterPortMass
  congr 1
  apply List.map_congr_left
  intro a aa
  simp only [Function.comp_def,w a aa,decide_eq_true_eq]

theorem nativePinMass_nonnegative (B : NativeBank v g) (u : NativePort v g) : 0≤nativePinMass B u :=
  sum_nonneg _ _ (fun e m => B.mass_nonneg e (List.mem_filter.mp m).1)

theorem roster_physical_remainder (H : List (HubPlacement v g)) (n : Nat) (order : v=2*n+1)
    (v0 : 0<v) (n0 : 0<n) {A : Nat} {δ L : Rat}
    (J : RosterJointBook H n A δ L (rosterLoadProfile H n v0)) (δ0 : 0<δ)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (r : Nat)
    (B : NativeBank v g)
    (all : B.lines=(rosterPins H (actualPinMask H old sk J.pin.exceptional r)).map RosterPin.line)
    (w : ∀ a∈rosterPins H (actualPinMask H old sk J.pin.exceptional r),B.mass a.line=rosterBase J.pin.O a.hub a.tip)
    (e : Edge v) :
    nativePinMass B (physicalPort (g:=g) e)≤1-J.residual e.low e.high := by
  let M := actualPinMask H old sk J.pin.exceptional r
  let k := indexIn (Edge.complete v) e (Edge.mem_complete e)
  have q : (Edge.complete v)[k.val]=e := index_lookup _ _ _
  rw [nativePinMass_actual B H M (rosterBase J.pin.O) all w]
  change rosterPortMass H M (rosterBase J.pin.O) (.inl k)≤_
  rw [roster_physical_credit_exact,q]
  by_cases eZ : e.low∈J.pin.exceptional ∧ e.high∈J.pin.exceptional
  · have no1 : ∀ h∈H,h.site=e.low→M h e.high=false := by
      intro h hn hx
      exact actual_pin_mask_exception H old sk J.pin.exceptional r hn (hx.symm ▸ eZ.1) eZ.2
    have no2 : ∀ h∈H,h.site=e.high→M h e.low=false := by
      intro h hn hx
      exact actual_pin_mask_exception H old sk J.pin.exceptional r hn (hx.symm ▸ eZ.2) eZ.1
    rw [roster_directed_zero H M _ e.low e.high no1,roster_directed_zero H M _ e.high e.low no2,Rat.zero_add]
    have s := (J.reserve e.low e.high).2
    grind
  · have p := Rat.le_trans (Rat.le_of_lt δ0) (J.pin.site_range e.low e.high eZ).1
    have q := Rat.le_trans (Rat.le_of_lt δ0) (J.pin.site_range e.high e.low (fun h => eZ ⟨h.2,h.1⟩)).1
    have book := rat_add_le (roster_directed_bound H M J.pin.O e.low e.high p)
      (roster_directed_bound H M J.pin.O e.high e.low q)
    have sem := J.exact_residual e.low e.high
    let P := rosterLoadProfile H n v0
    have cap := odd_host_half n order
    have nx := roster_normalized_host_scale H n v0 n0 e.low
    have ny := roster_normalized_host_scale H n v0 n0 e.high
    rw [←nx,←ny] at book
    have lp := roster_normalized_load_nonneg H n v0 n0 e.low
    have lq := roster_normalized_load_nonneg H n v0 n0 e.high
    have pos := Rat.add_nonneg (Rat.mul_nonneg lp p) (Rat.mul_nonneg lq q)
    have half := Rat.mul_le_mul_of_nonneg_right cap (Rat.mul_nonneg pos
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
    have i := Rat.mul_inv_cancel (2:Rat) (by decide)
    exact Rat.le_trans book (by simp only [sem,Rat.div_def]; grind)

theorem active_roster_slot_upper (H : List (HubPlacement v g))
    (O : Fin v→Fin v→Rat) (M : HubPlacement v g→Fin v→Bool) (i : Fin g) (y : Fin v)
    (pos : ∀ h∈H,h.guest=i→0≤O h.site y) :
    slotCredit H M (rosterBase O) i y≤
      (H.map (fun h => if h.guest=i then rosterBase O h y else 0)).sum := by
  unfold slotCredit
  apply rat_sum_map_le
  intro h m
  by_cases eq : h.guest=i
  · simp only [eq,ite_true]
    unfold targetCredit
    split
    · exact Rat.le_refl
    · exact roster_base_nonneg O h y (pos h m eq)
  · simp only [eq,ite_false]
    exact Rat.le_refl

/-- An actual list of desired color rates, zero at its unused role.
The caller pays the sum once and not separately for each palette. -/
def paletteRates (normal terminal direct secondary backup : Rat) (c : Fin 5) : Rat :=
  if c=0 then normal else if c=1 then terminal else if c=2 then direct else if c=3 then secondary else backup

theorem palette_rates_sum (normal terminal direct secondary backup : Rat) :
    ((List.finRange 5).map (paletteRates normal terminal direct secondary backup)).sum=
      normal+terminal+direct+secondary+backup := by
  have e : List.finRange 5=[0,1,2,3,4] := by decide
  rw [e]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,paletteRates]
  have h10 : (1:Fin 5)≠0 := by decide
  have h20 : (2:Fin 5)≠0 := by decide
  have h21 : (2:Fin 5)≠1 := by decide
  have h30 : (3:Fin 5)≠0 := by decide
  have h31 : (3:Fin 5)≠1 := by decide
  have h32 : (3:Fin 5)≠2 := by decide
  have h40 : (4:Fin 5)≠0 := by decide
  have h41 : (4:Fin 5)≠1 := by decide
  have h42 : (4:Fin 5)≠2 := by decide
  have h43 : (4:Fin 5)≠3 := by decide
  simp only [ite_eq_right h10,ite_eq_right h20,ite_eq_right h21,
    ite_eq_right h30,ite_eq_right h31,ite_eq_right h32,ite_eq_right h40,ite_eq_right h41,
    ite_eq_right h42,ite_eq_right h43,Rat.add_zero]
  grind

theorem palette_rates_nonneg (normal terminal direct secondary backup : Rat)
    (n : 0≤normal) (t : 0≤terminal) (d : 0≤direct) (s : 0≤secondary) (b : 0≤backup) :
    ∀ c,0≤paletteRates normal terminal direct secondary backup c := by
  intro c
  unfold paletteRates
  repeat (first | assumption | split)

end BHPT.AtomPrep.PinMerge
