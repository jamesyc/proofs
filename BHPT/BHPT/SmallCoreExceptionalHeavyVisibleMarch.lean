module
public import BHPT.SmallCoreExceptionalHeavyVisibleOffer

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k}

namespace HeavyDateRoster
variable (A : Z.HeavyDateRoster trees)

structure VisibleWorldRates (size : Nat) (Q W : List (Fin N)) (world : Z.HeavyWorld k) (i : Fin k) where
  wBan : List (Fin N)
  oc : Nat
  core : Nat
  cLoss : Nat
  dLoss : Nat
  fLoss : Nat
  ceiling : Nat
  visible : ∀ u∈(A.date i).todo.map Prod.fst,(visibleNeighbors (T:=trees i) (old:=(A.date i).aux) u).length≤ceiling
  room : Assisted.VisibleRoom Q W [] wBan (size*333/1000) oc core (A.date i).aux.length cLoss dLoss fLoss ceiling
  cap : (A.date i).donors.length+(A.date i).later.length≤core
  spots : (A.date i).selected.length≤oc
  small : 10000*cLoss≤size
  WtoQ : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) Q y).length≤cLoss
  WtoW : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) W y).length≤dLoss
  QtoW : ∀ y∈Q,(targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) W y).length≤dLoss
  auxToW : ∀ u∈(A.date i).aux,
    (targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) W ((A.image i).image u)).length≤fLoss
  paidDonorMask : world.meter.ban size p⊆wBan

theorem spend_visible_date {size a μ : Nat} {Q W : List (Fin N)} {C : Fin 3→List (Fin N)}
    {aux : Fin k→List (Fin N×Nat)} {ix : List (Fin k)}
    (base : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    (i : Fin k) (rest : List (Fin k)) (inAll : i∈ix) (notUsed : i∉rest)
    (world : Z.HeavyWorld k)
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux (i::rest) world)
    (rates : VisibleWorldRates Z A size Q W world i) :
    ∃ row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=rates.wBan) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=size*333/1000),
      let rct := row.paid
      
      Nonempty (ActualHeavyDateState Z A size C (schedule Z A ix) aux rest
        ⟨rct.after,rct.march,rct.nextBook,final world.loads rct.bill,rct.nextMeter Z world.meter⟩) := by
  have ready := original_date_visible_offer Z (A.date i) world.paid Q W rates.wBan C (A.kind i) i
    world.pairs world.loads aux (schedule Z A ix) (schedule Z A rest)
    base.big base.cutoff rates.room rates.visible base.cellND base.cellQ base.cellRoom base.separate
    rates.cap rates.spots rates.small rates.WtoQ rates.WtoW rates.QtoW rates.auxToW
    (base.donors i inAll) base.palette (base.oldSafe i inAll) (base.selectedScale i inAll)
    base.auxRow base.auxCol base.mean base.jump base.funds P.auxBook
    (P.unplaced i List.mem_cons_self) (base.auxDates i inAll) (base.selectedMass i inAll)
    P.accounting (fun j _=>P.chosenSize j)
  obtain ⟨offer⟩ := ready
  have auxBook : ∀ u∈(A.date i).aux,(A.image i).image u∈Q→(A.image i).image u∈world.pairs.atGuest i := by
    intro u hu hx
    have h := (base.auxDates i inAll).mem_iff.mpr
      (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,hu,rfl⟩,decide_eq_true hx⟩)
    rw [←P.auxBook.weights.exact i,P.auxBook.rowEq i,P.unplaced i List.mem_cons_self,List.nil_append]
    exact h
  obtain ⟨row⟩ := original_date_advance_traced Z (A.date i) (fun u=>C (A.kind i u)) world.timeline
    offer (by have := base.big;omega) rates.room.disjoint
    (fun u=>base.cellQ _) (base.donors i inAll) auxBook
  let rct := row.paid
  have heavy u (h : u∈(jobs Z A C i).originalSelected) :
      largeSite size (tipCount (trees i) u)=true :=
    base.selectedScale i inAll u ((A.date i).sampled_todo.mem_iff.mp h)
  let next := HeavyDatedJob.Receipt.carryWeights Z rct P.auxBook heavy
  have progress := HeavyDatedJob.Receipt.carryProgress Z rct (A.kind i) rfl P.accounting
  have stock : mass (jobs Z A C i).originalSelected (tipCount (trees i))≤10009*size := by
    have h := ((A.date i).sampled_todo.map (tipCount (trees i))).sum_nat
    change ((sampled (A.date i).todo).map (tipCount (trees i))).sum≤_
    rw [h]
    exact base.selectedMass i inAll
  have meter := HeavyDatedJob.Receipt.next_meter_caps Z rct world.meter P.wholeDonor
    rates.paidDonorMask rates.room.disjoint (base.rosterMin i inAll) (base.rosterCap i inAll)
    (by decide +kernel) (by decide +kernel) stock
  refine ⟨row,⟨⟨next,progress,?_,?_,meter⟩⟩⟩
  · intro j jm
    have no : j≠i := fun eq=>notUsed (eq ▸ jm)
    simpa only [next,HeavyDatedJob.Receipt.carryWeights,WeightedHeavyPrefix.settle,ite_eq_right no]
      using P.unplaced j (List.mem_cons_of_mem _ jm)
  · intro j
    by_cases h : j=i
    · subst j
      change mass (if i=i then
        (((jobs Z A C i).originalSelected).map (fun u=>(rct.placement.image u,tipCount (trees i) u))).reverse++
          P.auxBook.paid i else P.auxBook.paid i) Prod.snd≤10009*size
      rw [ite_eq_left rfl,P.unplaced i List.mem_cons_self,List.append_nil]
      change (((((jobs Z A C i).originalSelected).map
        (fun u=>(rct.placement.image u,tipCount (trees i) u))).reverse).map Prod.snd).sum≤_
      rw [((List.reverse_perm _).map Prod.snd).sum_nat,List.map_map]
      exact stock
    · simpa only [next,HeavyDatedJob.Receipt.carryWeights,WeightedHeavyPrefix.settle,ite_eq_right h]
        using P.chosenSize j


theorem march_visible_dates {size a μ : Nat} {Q W : List (Fin N)} {C : Fin 3→List (Fin N)}
    {aux : Fin k→List (Fin N×Nat)} {ix : List (Fin k)}
    (base : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    (guard : List (Fin k)→Z.HeavyWorld k→Prop)
    (rates : ∀ i rest world, i∈ix → guard (i::rest) world →
      ActualHeavyDateState Z A size C (schedule Z A ix) aux (i::rest) world →
      ∃ rate : VisibleWorldRates Z A size Q W world i,
        ∀ row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
          (wBan:=rate.wBan) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=size*333/1000),
          let r := row.paid
          guard rest ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩)
    (left : List (Fin k)) (roster : left⊆ix) (nd : left.Nodup) (world : Z.HeavyWorld k)
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux left world) (entry : guard left world) :
    ∃ target : Z.HeavyWorld k,
      Nonempty (TracedRun Z A C Q W (size*333/1000) left world target) ∧
      Nonempty (ActualHeavyDateState Z A size C (schedule Z A ix) aux [] target) ∧ guard [] target := by
  induction left generalizing world with
  | nil => exact ⟨world,⟨.done world⟩,⟨P⟩,entry⟩
  | cons i rest ih =>
    obtain ⟨rate,keep⟩ := rates i rest world (roster List.mem_cons_self) entry P
    obtain ⟨row,⟨next⟩⟩ := spend_visible_date Z A base i rest (roster List.mem_cons_self)
      (List.nodup_cons.mp nd).1 world P rate
    obtain ⟨target,⟨tail⟩,last,agrees⟩ := ih
      (fun _ h => roster (List.mem_cons_of_mem _ h)) (List.nodup_cons.mp nd).2 _ next (keep row)
    exact ⟨target,⟨.add rate.wBan row tail⟩,last,agrees⟩

end HeavyDateRoster
end BHPT.SmallCore.Regular.Layout
