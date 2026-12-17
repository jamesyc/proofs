module
public import BHPT.AtomRosterPinOdd
public import BHPT.PinHubRealization

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

def lineSourceKey (e : Line (Edge.complete v).length (slotTable g v).length) :
    Option (Fin g×Fin v) :=
  let p := (Edge.complete v)[e.1.val]
  let j := (slotTable g v)[e.2.val]
  if j.2=p.low then some (j.1,p.high)
  else if j.2=p.high then some (j.1,p.low) else none

theorem pin_line_source (a : PinName v g) : lineSourceKey (pinLine a)=some (a.guest,a.host) := by
  have e := Sum.inl.inj (show (Sum.inl _ : TerminalMoments.Address v g)=.inl a.edge from literal_left a)
  have j := Sum.inr.inj (show (Sum.inr _ : TerminalMoments.Address v g)=.inr (a.guest,a.tip) from literal_right a)
  unfold lineSourceKey
  rw [e,j]
  unfold PinName.edge Edge.ofDistinct
  by_cases l : a.host.val<a.tip.val
  · simp [l,Edge.low,Edge.high,Ne.symm a.distinct]
  · simp [l,Edge.low,Edge.high]

def rosterHubTest (h : HubPlacement v g) (e : Line (Edge.complete v).length (slotTable g v).length) : Bool :=
  decide (lineSourceKey e=some (hubKey h))

theorem tested_roster_hub (h : HubPlacement v g) (a : RosterPin v g) :
    rosterHubTest h a.line=true ↔ hubKey a.hub=hubKey h := by
  simp only [rosterHubTest,RosterPin.line,pin_line_source,decide_eq_true_eq,Option.some.injEq]
  rfl

def rosterHubOffer (h : HubPlacement v g) (p : 0<h.pins) :
    HubOffer (Edge.complete v).length (slotTable g v).length :=
  ⟨rosterHubTest h,h.pins,p⟩

private theorem sum_one_key [DecidableEq β] (L : List α) (key : α→β) (f : α→Rat)
    (nd : (L.map key).Nodup) {h : α} (m : h∈L) :
    (L.map fun a => if key a=key h then f a else 0).sum=f h := by
  induction L with
  | nil => simp at m
  | cons a L ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with e|m
    · subst a
      have q (z : α) (hz : z∈L) : (if key z=key h then f z else 0)=0 := by
        have ne : key z≠key h := fun p => no (p ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)
        simp [ne]
      simp only [List.map_cons,List.sum_cons,ite_true]
      rw [List.map_congr_left q,rat_sum_const,Rat.mul_zero,Rat.add_zero]
    · have ne : key a≠key h := fun p => no (p.symm ▸ List.mem_map.mpr ⟨h,m,rfl⟩)
      simp only [List.map_cons,List.sum_cons,ite_eq_right ne,Rat.zero_add,ih nd' m]

private theorem sum_roster_targets (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (F : HubPlacement v g→Fin v→Rat) :
    ((rosterPins H M).map (fun a => F a.hub a.tip)).sum=
      (H.map fun h => anchorSum (targetCredit M F h)).sum := by
  induction H with
  | nil => rfl
  | cons h H ih =>
    simp only [rosterPins,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [show ((H.flatMap (pinTargets M)).map (fun a => F a.hub a.tip)).sum=_
        from ih]
    congr 1
    unfold pinTargets anchorSum
    generalize e : List.finRange v = L
    clear e
    induction L with
    | nil => rfl
    | cons y L j =>
      by_cases ne : h.site≠y <;> by_cases ok : M h y=true <;>
        simp [pinTarget,ne,ok,targetCredit,j,Rat.zero_add]

theorem roster_hub_projected_mass (H : List (HubPlacement v g)) (M : HubPlacement v g→Fin v→Bool)
    (A : HubPlacement v g→Fin v→Rat) (h : HubPlacement v g)
    (nd : (H.map hubKey).Nodup) (mem : h∈H) :
    ((((rosterPins H M).map RosterPin.line).filter (rosterHubTest h)).map
      (rosterLineMass H M A)).sum=anchorSum (targetCredit M A h) := by
  rw [sum_filter_as_ite,List.map_map]
  have w := List.map_congr_left (l := rosterPins H M)
    (f := (fun e => if rosterHubTest h e then rosterLineMass H M A e else 0) ∘ RosterPin.line)
    (g := fun a => if hubKey a.hub=hubKey h then A a.hub a.tip else 0)
    (fun a m => by simp only [Function.comp_def,tested_roster_hub,roster_line_mass_exact A nd m])
  rw [w,sum_roster_targets H M (fun x y => if hubKey x=hubKey h then A x y else 0)]
  have L (z : HubPlacement v g) :
      anchorSum (targetCredit M (fun x y => if hubKey x=hubKey h then A x y else 0) z)=
        (if hubKey z=hubKey h then anchorSum (targetCredit M A z) else 0) := by
    by_cases p : hubKey z=hubKey h
    · rw [ite_eq_left p]
      apply congrArg anchorSum
      funext y
      simp [targetCredit,p]
    · rw [ite_eq_right p]
      unfold anchorSum
      rw [List.map_congr_left (g := fun _ => (0:Rat)) (fun y _ => by simp [targetCredit,p]),rat_sum_const,Rat.mul_zero]
  rw [List.map_congr_left (fun z _ => L z)]
  exact sum_one_key H hubKey (fun x => anchorSum (targetCredit M A x)) nd mem

end BHPT.AtomPrep.PinMerge
