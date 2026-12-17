module
public import BHPT.AtomRosterPinBank

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

def targetCredit (M : HubPlacement v g→Fin v→Bool) (A : HubPlacement v g→Fin v→Rat)
    (h : HubPlacement v g) (y : Fin v) : Rat :=
  if h.site≠y ∧ M h y=true then A h y else 0

private theorem sum_flat (L : List α) (f : α→List β) (p : β→Rat) :
    ((L.flatMap f).map p).sum=(L.map (fun x => ((f x).map p).sum)).sum := by
  induction L with
  | nil => rfl
  | cons u L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem sum_options (L : List α) (f : α→Option β) (p : β→Rat) :
    ((L.filterMap f).map p).sum=(L.map (fun x => ((f x).map p).getD 0)).sum := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    cases h : f u <;> simp [h,ih,Rat.zero_add]

theorem roster_projection_rows
    (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool) (A : HubPlacement v g→Fin v→Rat)
    (x : NativePort v g) (test : HubPlacement v g→Fin v→Bool)
    (what : ∀ a : RosterPin v g,touch x a.line↔test a.hub a.tip=true) :
    rosterPortMass H M A x=
      (H.map (fun h => ((List.finRange v).map (fun y => if test h y then targetCredit M A h y else 0)).sum)).sum := by
  rw [rosterPortMass,rosterPins,sum_flat]
  congr 1
  apply List.map_congr_left
  intro h _
  rw [pinTargets,sum_options]
  congr 1
  apply List.map_congr_left
  intro y _
  by_cases e : h.site≠y
  · by_cases ok : M h y=true
    · simp only [pinTarget,dite_eq_left e,ite_eq_left ok,Option.map_some,Option.getD_some,
        targetCredit,ite_eq_left (And.intro e ok)]
      exact ite_congr (propext (what ⟨h,y,e⟩)) (fun _ => rfl) (fun _ => rfl)
    · simp [pinTarget,e,ok,targetCredit]
  · simp [pinTarget,e,targetCredit]

private theorem sum_pick (f : Fin v→Rat) (y : Fin v) :
    ((List.finRange v).map (fun z => if z=y then f z else 0)).sum=f y := by
  have e : (fun z => if z=y then f z else 0)=(fun z => f z*indicator (decide (z=y))) := by
    funext z
    by_cases e : z=y <;> simp [e,indicator,Rat.mul_one,Rat.mul_zero]
  rw [e]
  exact observe_single_site f y

def slotCredit (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (i : Fin g) (y : Fin v) : Rat :=
  (H.map fun h => if h.guest=i then targetCredit M A h y else 0).sum

theorem roster_slot_credit_exact (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (k : Fin (slotTable g v).length) :
    rosterPortMass H M A (.inr k)=
      slotCredit H M A ((slotTable g v)[k.val]).1 ((slotTable g v)[k.val]).2 := by
  let z := (slotTable g v)[k.val]
  have p (a : RosterPin v g) :
      touch (.inr k) a.line ↔ decide (a.hub.guest=z.1 ∧ a.tip=z.2)=true := by
    rw [roster_slot_touch,decide_eq_true_eq]
    exact ⟨fun h => Prod.mk.inj h.symm,fun h => (Prod.ext h.1 h.2).symm⟩
  rw [roster_projection_rows H M A (.inr k) (fun h y => decide (h.guest=z.1 ∧ y=z.2)) p,slotCredit]
  congr 1
  apply List.map_congr_left
  intro h _
  change _=if h.guest=z.1 then targetCredit M A h z.2 else 0
  by_cases H : h.guest=z.1
  · simp only [H,true_and,decide_eq_true_eq,ite_true]
    exact sum_pick (targetCredit M A h) z.2
  · simp [H,rat_sum_const,Rat.mul_zero]

private theorem physical_orientations (a : RosterPin v g) (e : Edge v) :
    e=a.name.edge ↔ (a.hub.site=e.low ∧ a.tip=e.high) ∨ (a.hub.site=e.high ∧ a.tip=e.low) := by
  have L : e.low.val<e.high.val := e.property
  have N : ¬e.high.val<e.low.val := by omega
  let b : PinName v g := ⟨e.low,e.high,a.hub.guest,e.low_ne_high⟩
  have o : b.edge=e := by
    unfold PinName.edge Edge.ofDistinct
    change (if h : e.low.val<e.high.val then _ else _)=e
    rw [dite_eq_left L]
    exact Subtype.ext rfl
  constructor
  · intro p
    exact physical_name_exact (p.symm.trans o.symm)
  · intro p
    have q : a.name.edge.val=e.val := by
      change (Edge.ofDistinct a.hub.site a.tip a.distinct).val=e.val
      unfold Edge.ofDistinct
      rcases p with ⟨h,t⟩|⟨h,t⟩
      · simp only [h,t,dite_eq_left L]
        rfl
      · simp only [h,t,dite_eq_right N]
        rfl
    exact (Subtype.ext q).symm

def directedCredit (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (x y : Fin v) : Rat :=
  (H.map fun h => if h.site=x then targetCredit M A h y else 0).sum

theorem roster_physical_credit_exact (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (k : Fin (Edge.complete v).length) :
    let e := (Edge.complete v)[k.val]
    rosterPortMass H M A (.inl k)=
      directedCredit H M A e.low e.high+directedCredit H M A e.high e.low := by
  let e := (Edge.complete v)[k.val]
  change rosterPortMass H M A (.inl k)=_
  have p (a : RosterPin v g) :
      touch (.inl k) a.line ↔ decide ((a.hub.site=e.low ∧ a.tip=e.high) ∨
        (a.hub.site=e.high ∧ a.tip=e.low))=true := by
    rw [roster_edge_touch,decide_eq_true_eq,physical_orientations]
  rw [roster_projection_rows H M A (.inl k) (fun h y => decide ((h.site=e.low ∧ y=e.high) ∨ (h.site=e.high ∧ y=e.low))) p,directedCredit,directedCredit,←rat_sum_map_add]
  congr 1
  apply List.map_congr_left
  intro h _
  change _=(if h.site=e.low then _ else _)+(if h.site=e.high then _ else _)
  by_cases a : h.site=e.low
  · simp only [a,e.low_ne_high,true_and,false_and,or_false,decide_eq_true_eq,ite_true,ite_false,Rat.add_zero]
    exact sum_pick (targetCredit M A h) e.high
  · by_cases b : h.site=e.high
    · simp only [b,Ne.symm e.low_ne_high,false_and,true_and,false_or,decide_eq_true_eq,ite_false,ite_true,Rat.zero_add]
      exact sum_pick (targetCredit M A h) e.low
    · simp [a,b,rat_sum_const,Rat.mul_zero,Rat.zero_add]

end BHPT.AtomPrep.PinMerge
