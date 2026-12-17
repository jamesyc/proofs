module
public import BHPT.SmallCoreExceptionalHeavyDateReady

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k}

structure HeavyDateRoster (trees : Family k) where
  old : ∀ i,List (Fin (trees i).order)
  image : ∀ i,PartialEmbedding (trees i).graph Z.hostGraph (old i)
  date : ∀ i,HeavyOriginalDate (trees i) Z.hostGraph (old i) (image i)
  kind : ∀ i,Fin (trees i).order→Fin 3

namespace HeavyDateRoster
variable (A : Z.HeavyDateRoster trees)
def jobs (C : Fin 3→List (Fin N)) (i : Fin k) := Z.chronologicalHeavyJob (A.date i) (fun u=>C (A.kind i u))
def rowSchedule (i : Fin k) : List ScheduledWeight :=
  (sampled (A.date i).todo).map (fun u=>(A.kind i u,tipCount (trees i) u))
def schedule (L : List (Fin k)) := L.flatMap (rowSchedule Z A)

structure ActualHeavyDateState (size : Nat) (C : Fin 3→List (Fin N)) (plan : List ScheduledWeight) (aux : Fin k→List (Fin N×Nat))
    (left : List (Fin k)) (world : Z.HeavyWorld k) where
  auxBook : WeightedHeavyPrefix world.pairs size aux world.loads
  accounting : ActualHeavyProgress C (size*333/1000) plan (schedule Z A left) world.loads
  unplaced : ∀ i∈left,auxBook.paid i=[]
  chosenSize : ∀ i,mass (auxBook.paid i) Prod.snd≤10009*size
  wholeDonor : world.meter.Caps size p

structure HeavyInitialGeometry (size : Nat) (Q W : List (Fin N)) (C : Fin 3→List (Fin N))
    (a μ : Nat) (aux : Fin k→List (Fin N×Nat)) (ix : List (Fin k)) : Prop where
  big : 1000000≤size
  cutoff : heavyPairCutoff (a+10031)≤size
  cellND : ∀ c,(C c).Nodup
  cellQ : ∀ c,C c⊆Q
  cellRoom : ∀ c,size/3≤(C c).length
  separate : ∀ c d,c≠d→∀ x∈C c,x∉C d
  palette : Q++W⊆Z.outerLabels
  oldSafe : ∀ i∈ix,∀ u∈A.old i,(A.image i).image u∈Z.outerLabels
  auxDates : ∀ i∈ix,((aux i).map Prod.fst).Perm
    (((A.date i).aux.map (A.image i).image).filter (fun x=>decide (x∈Q)))
  donors : ∀ i∈ix,∀ u∈(A.date i).donors,(A.image i).image u∈W
  selectedScale : ∀ i∈ix,∀ u∈(A.date i).selected,largeSite size (tipCount (trees i) u)=true
  rosterMin : ∀ i∈ix,∀ u∈(jobs Z A C i).originalSelected++(A.date i).aux,
    (10:Nat)^50≤tipCount (trees i) u
  rosterCap : ∀ i∈ix,mass ((jobs Z A C i).originalSelected++(A.date i).aux)
      (tipCount (trees i))≤(10:Nat)^40*size
  selectedMass : ∀ i∈ix,mass (A.date i).selected (tipCount (trees i))≤10009*size
  auxRow : ∀ i,mass (aux i) Prod.snd≤a*size
  auxCol : ∀ x,Series (fun i=>forestLoad (aux i) x)≤a*size
  mean : μ≤10009*size
  jump : ∀ t∈schedule Z A ix,t.2≤9*size
  funds : ∀ c,3*cellCharge c (schedule Z A ix)≤size*μ+27*size

structure WorldRates (size : Nat) (Q W : List (Fin N)) (world : Z.HeavyWorld k) (i : Fin k) where
  wBan : List (Fin N)
  oc : Nat
  core : Nat
  cLoss : Nat
  dLoss : Nat
  fLoss : Nat
  room : Assisted.Room Q W [] wBan (size*333/1000) oc core (A.date i).aux.length cLoss dLoss fLoss
  cap : (A.date i).donors.length+(A.date i).later.length≤core
  spots : (A.date i).selected.length≤oc
  small : 10000*cLoss≤size
  WtoQ : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) Q y).length≤cLoss
  WtoW : ∀ y∈W,(targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) W y).length≤dLoss
  QtoW : ∀ y∈Q,(targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) W y).length≤dLoss
  auxToW : ∀ u∈(A.date i).aux,
    (targetsInto (Z.heavyReopenedDebit (A.date i) world.paid) W ((A.image i).image u)).length≤fLoss
  paidDonorMask : world.meter.ban size p⊆wBan

/-- This consumes real chronology and an exact donor-rate invoice,
builds the original CoreRun itself, then returns its actual paid
receipt, updated original book, schedule, and donor state. -/
theorem spend_date {size a μ : Nat} {Q W : List (Fin N)} {C : Fin 3→List (Fin N)}
    {aux : Fin k→List (Fin N×Nat)} {ix : List (Fin k)}
    (base : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    (i : Fin k) (rest : List (Fin k)) (inAll : i∈ix) (notUsed : i∉rest)
    (world : Z.HeavyWorld k)
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux (i::rest) world)
    (rates : WorldRates Z A size Q W world i) :
    ∃ rct : HeavyDatedJob.Receipt Z (jobs Z A C i) world.paid Q W [] rates.wBan i
      world.pairs world.loads (size*333/1000),
      Nonempty (ActualHeavyDateState Z A size C (schedule Z A ix) aux rest
        ⟨rct.after,rct.march,rct.nextBook,final world.loads rct.bill,rct.nextMeter Z world.meter⟩) := by
  have ready := original_date_heavy_offer Z (A.date i) world.paid Q W rates.wBan C (A.kind i) i
    world.pairs world.loads aux (schedule Z A ix) (schedule Z A rest)
    base.big base.cutoff rates.room base.cellND base.cellQ base.cellRoom base.separate
    rates.cap rates.spots rates.small rates.WtoQ rates.WtoW rates.QtoW rates.auxToW
    (base.donors i inAll) base.palette (base.oldSafe i inAll) (base.selectedScale i inAll)
    base.auxRow base.auxCol base.mean base.jump base.funds P.auxBook
    (P.unplaced i List.mem_cons_self) (base.auxDates i inAll) (base.selectedMass i inAll)
    P.accounting (fun j _=>P.chosenSize j)
  obtain ⟨offer⟩ := ready
  obtain ⟨rct⟩ := HeavyDatedJob.advance Z (jobs Z A C i) world.paid world.timeline Q W []
    rates.wBan _ (by have := base.big;omega) i world.pairs world.loads offer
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
  refine ⟨rct,⟨⟨next,progress,?_,?_,meter⟩⟩⟩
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

/-- A finite heavy march mutates one physical world; the stock/rate producer is
consulted at the literal preceding world, not at a separately chosen packing. -/
theorem march_dates {size a μ : Nat} {Q W : List (Fin N)} {C : Fin 3→List (Fin N)}
    {aux : Fin k→List (Fin N×Nat)} {ix : List (Fin k)}
    (base : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    (rates : ∀ i rest world, i∈ix →
      ActualHeavyDateState Z A size C (schedule Z A ix) aux (i::rest) world →
      Nonempty (WorldRates Z A size Q W world i))
    (left : List (Fin k)) (roster : left⊆ix) (nd : left.Nodup) (world : Z.HeavyWorld k)
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux left world) :
    ∃ target : Z.HeavyWorld k,
      Nonempty (Z.HeavyFamilyRun (jobs Z A C) Q W [] (size*333/1000) left world target) ∧
      Nonempty (ActualHeavyDateState Z A size C (schedule Z A ix) aux [] target) := by
  induction left generalizing world with
  | nil => exact ⟨world,⟨.done world⟩,⟨P⟩⟩
  | cons i rest ih =>
    obtain ⟨rate⟩ := rates i rest world (roster List.mem_cons_self) P
    obtain ⟨rct,⟨next⟩⟩ := spend_date Z A base i rest (roster List.mem_cons_self)
      (List.nodup_cons.mp nd).1 world P rate
    obtain ⟨target,⟨tail⟩,last⟩ := ih
      (fun _ h => roster (List.mem_cons_of_mem _ h)) (List.nodup_cons.mp nd).2 _ next
    exact ⟨target,⟨.add rate.wBan rct tail⟩,last⟩

end HeavyDateRoster
end BHPT.SmallCore.Regular.Layout
