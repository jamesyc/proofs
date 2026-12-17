module
public import BHPT.AtomRosterPinList
public import BHPT.AtomTraceLaw

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

theorem roster_slot_touch (a : RosterPin v g) (k : Fin (slotTable g v).length) :
    touch (.inr k) a.line ↔ (slotTable g v)[k.val]=(a.hub.guest,a.tip) := by
  have rt : literalPort (right a.line)=.inr (a.hub.guest,a.tip) := literal_right a.name
  constructor
  · rintro (bad|ok)
    · exact False.elim (Sum.inr_ne_inl bad)
    · exact Sum.inr.inj ((congrArg literalPort ok).trans rt)
  · intro good
    exact .inr (literal_port_inj
      ((congrArg Sum.inr good : literalPort (.inr k)=_).trans rt.symm))

theorem roster_edge_touch (a : RosterPin v g) (k : Fin (Edge.complete v).length) :
    touch (.inl k) a.line ↔ (Edge.complete v)[k.val]=a.name.edge := by
  have lt : literalPort (left a.line)=.inl a.name.edge := literal_left a.name
  constructor
  · rintro (ok|bad)
    · exact Sum.inl.inj ((congrArg literalPort ok).trans lt)
    · exact False.elim (Sum.inl_ne_inr bad)
  · intro good
    exact .inl (literal_port_inj
      ((congrArg Sum.inl good : literalPort (.inl k)=_).trans lt.symm))

theorem find_exact_by_key [DecidableEq β] (L : List α) (key : α→β)
    (nd : (L.map key).Nodup) {a : α} (h : a∈L) :
    L.find? (fun b => decide (key b=key a))=some a := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with e|m
    · subst b
      exact List.find?_cons_of_pos (decide_eq_true rfl)
    · have neq : key b≠key a := fun k => no (k.symm ▸ List.mem_map.mpr ⟨a,m,rfl⟩)
      rw [List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using neq)]
      exact ih nd' m

def rosterLineMass (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat)
    (e : Line (Edge.complete v).length (slotTable g v).length) : Rat :=
  match (rosterPins H M).find? (fun a => decide (a.line=e)) with
  | none => 0
  | some a => A a.hub a.tip

theorem roster_line_mass_exact {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (A : HubPlacement v g→Fin v→Rat) (nd : (H.map hubKey).Nodup)
    {a : RosterPin v g} (m : a∈rosterPins H M) :
    rosterLineMass H M A a.line=A a.hub a.tip := by
  unfold rosterLineMass
  rw [find_exact_by_key _ _ (roster_pin_lines_unique H M nd) m]

def rosterPortMass (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (x : NativePort v g) : Rat :=
  ((rosterPins H M).map (fun a => if touch x a.line then A a.hub a.tip else 0)).sum

theorem roster_port_line_mass (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (nd : (H.map hubKey).Nodup) (x : NativePort v g) :
    (((rosterPins H M).map RosterPin.line).map
      (fun e => if touch x e then rosterLineMass H M A e else 0)).sum=rosterPortMass H M A x := by
  unfold rosterPortMass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a m
  simp only [Function.comp_def,roster_line_mass_exact A nd m]

/-- Genuine pin bank indexed by the old-hub roster, rather than
a list of independently presumed locally realizable addresses. -/
def rosterBank (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (nd : (H.map hubKey).Nodup)
    (norm : ∀ h∈H,∀ y, M h y=true→0≤A h y)
    (scale room : Rat) (scale0 : 0≤scale) (fits : scale*room≤1)
    (cap : ∀ x,rosterPortMass H M A x≤room) : NativeBank v g where
  lines := (rosterPins H M).map RosterPin.line
  mass := rosterLineMass H M A
  scale := scale
  room := room
  mass_nonneg e h := by
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    rw [roster_line_mass_exact A nd m]
    have q := mem_roster_pins.mp m
    exact norm a.hub q.1 a.tip q.2
  scale_nonneg := scale0
  room_limit := fits
  row_room x := by rw [roster_port_line_mass H M A nd x]; exact cap x

theorem roster_bank_named (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (nd : (H.map hubKey).Nodup)
    (norm : ∀ h∈H,∀ y,M h y=true→0≤A h y)
    (scale room : Rat) (scale0 : 0≤scale) (fits : scale*room≤1)
    (cap : ∀ x,rosterPortMass H M A x≤room) :
    (rosterBank H M A nd norm scale room scale0 fits cap).named (rosterHome H) :=
  fun _ m => roster_pin_lines_named H M m

end BHPT.AtomPrep.PinMerge
