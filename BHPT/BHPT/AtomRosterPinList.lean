module
public import BHPT.AtomHubAdmittedRun

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor
variable {v g : Nat}

def hubKey (h : HubPlacement v g) : Fin g×Fin v := (h.guest,h.site)

theorem GreedyHubRun.roster_keys_unique {H C : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList H R C) (old : (H.map hubKey).Nodup) :
    (C.map hubKey).Nodup := by
  induction run with
  | done => exact old
  | @place H r R h C gi sz allowed least rest ih =>
    apply ih
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,old⟩
    intro m
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp m
    have s := (Prod.mk.inj eq).2
    have a : u.guest=r.1 := (Prod.mk.inj eq).1.trans gi
    exact allowed (List.mem_append_left _
      (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true a⟩,s⟩))

structure RosterPin (v g : Nat) where
  hub : HubPlacement v g
  tip : Fin v
  distinct : hub.site≠tip

def RosterPin.name (a : RosterPin v g) : PinName v g :=
  ⟨a.hub.site,a.tip,a.hub.guest,a.distinct⟩

def RosterPin.line (a : RosterPin v g) :=
  pinLine a.name

theorem roster_line_identity {a b : RosterPin v g} (h : a.line=b.line) :
    hubKey a.hub=hubKey b.hub ∧ a.tip=b.tip := by
  have e := congrArg (literalPort ∘ left) h
  have l := congrArg (literalPort ∘ right) h
  change literalPort (left (pinLine a.name))=literalPort (left (pinLine b.name)) at e
  change literalPort (right (pinLine a.name))=literalPort (right (pinLine b.name)) at l
  rw [literal_left,literal_left] at e
  rw [literal_right,literal_right] at l
  obtain ⟨i,t⟩ := Prod.mk.inj (Sum.inr.inj l)
  obtain q|q := physical_name_exact (Sum.inl.inj e)
  · exact ⟨Prod.ext i q.1,t⟩
  · exact False.elim (b.distinct (q.2.symm.trans t))

def pinTarget (M : HubPlacement v g→Fin v→Bool) (h : HubPlacement v g) (y : Fin v) :
    Option (RosterPin v g) :=
  if e : h.site≠y then if M h y then some ⟨h,y,e⟩ else none else none

def pinTargets (M : HubPlacement v g→Fin v→Bool) (h : HubPlacement v g) :
    List (RosterPin v g) := (List.finRange v).filterMap (pinTarget M h)

def rosterPins (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool) :
    List (RosterPin v g) := H.flatMap (pinTargets M)

theorem pin_target_name (M : HubPlacement v g→Fin v→Bool) {h : HubPlacement v g} {y : Fin v}
    {a : RosterPin v g} (mem : pinTarget M h y=some a) :
    a.hub=h ∧ a.tip=y ∧ M h y=true := by
  by_cases e : h.site≠y
  · by_cases ok : M h y
    · have eq := Option.some.inj (by simpa only [pinTarget,dite_eq_left e,ite_eq_left ok] using mem :
          some (⟨h,y,e⟩ : RosterPin v g)=some a)
      subst a
      exact ⟨rfl,rfl,ok⟩
    · simp [pinTarget,e,ok] at mem
  · simp [pinTarget,e] at mem

theorem mem_pin_targets {M : HubPlacement v g→Fin v→Bool} {h : HubPlacement v g}
    {a : RosterPin v g} : a∈pinTargets M h ↔ a.hub=h ∧ M h a.tip=true := by
  constructor
  · intro m
    obtain ⟨y,_,o⟩ := List.mem_filterMap.mp m
    obtain ⟨s,t,q⟩ := pin_target_name M o
    exact ⟨s,t.symm ▸ q⟩
  · rintro ⟨h,ok⟩
    subst h
    exact List.mem_filterMap.mpr ⟨a.tip,List.mem_finRange _,
      by simp only [pinTarget,dite_eq_left a.distinct,ite_eq_left ok]⟩

theorem mem_roster_pins {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    {a : RosterPin v g} : a∈rosterPins H M ↔ a.hub∈H ∧ M a.hub a.tip=true := by
  constructor
  · intro m
    obtain ⟨h,hh,p⟩ := List.mem_flatMap.mp m
    obtain ⟨q,k⟩ := mem_pin_targets.mp p
    exact ⟨q.symm ▸ hh,q.symm ▸ k⟩
  · rintro ⟨hh,k⟩
    exact List.mem_flatMap.mpr ⟨a.hub,hh,mem_pin_targets.mpr ⟨rfl,k⟩⟩

/-- Each eligible oriented roster entry appears once. Opposite physical
directions may share the physical port, but their distinct tips
keep the physical-port/slot pair distinct. -/
theorem roster_pin_lines_unique (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (nd : (H.map hubKey).Nodup) : ((rosterPins H M).map RosterPin.line).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro h _
    apply List.pairwise_filterMap.mpr
    apply (List.nodup_finRange v).imp
    intro y z ne a aa b bb ab
    exact ne ((pin_target_name M aa).2.1.symm.trans
      ((roster_line_identity ab).2.trans (pin_target_name M bb).2.1))
  · have k := List.pairwise_map.mp nd
    apply k.imp
    intro h j ne a ha b hb eq
    obtain ⟨s,t⟩ := roster_line_identity eq
    rw [(mem_pin_targets.mp ha).1,(mem_pin_targets.mp hb).1] at s
    exact ne s

theorem roster_pin_lines_named (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    {e : Line (Edge.complete v).length (slotTable g v).length}
    (p : e∈(rosterPins H M).map RosterPin.line) :
    ∃ a : PinName v g,e=pinLine a ∧ rosterHome H a.guest a.host := by
  obtain ⟨b,bb,rfl⟩ := List.mem_map.mp p
  exact ⟨b.name,rfl,b.hub,(mem_roster_pins.mp bb).1,rfl,rfl⟩

end BHPT.AtomPrep.PinMerge
