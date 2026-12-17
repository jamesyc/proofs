module
public import BHPT.SmallCoreExceptionalHeavyReserve

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy Regular.Layout.SpreadMarch
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
variable {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}
variable {before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
    {back : List (Edge (m+1+p))}
variable {tariff : GuardTariffs} {baseHeads : Fin (m+1+p)→Nat}
variable {degreeOther tipOther : List (Fin (m+1+p)×Nat)}

structure NativeMarchScales (size : Nat) (ix : List (Fin k)) (fixed : List (Fin N×Nat)) where
  cap : Fin k→Nat
  core : Fin k→Nat
  maxDonorLoss : Nat
  backgroundForward : Nat
  backgroundDegree : Nat
  band : Q.length=size
  bank : 10000*size≤W.length
  coreFits : ∀ i∈ix,1000*core i≤W.length
  injectFits : ∀ i∈ix,100*(cap i+(A.date i).aux.length)≤size
  donorLoss : 4*maxDonorLoss≤W.length
  degreeFits : backgroundDegree+tariff.degreeStop+tariff.degreeBump≤maxDonorLoss
  reverseFits : size/10^90≤maxDonorLoss
  off : ∀ x∈W,x∉Q
  qND : Q.Nodup
  wND : W.Nodup
  localCore : ∀ i∈ix,(A.date i).donors.length+(A.date i).later.length≤core i
  localCap : ∀ i∈ix,(A.date i).selected.length≤cap i
  visible : ∀ i∈ix,∀ u∈(A.date i).later,(visibleNeighbors (T:=trees i) (old:=(A.date i).aux) u).length≤10^30+3
  forward : ∀ x∈W,(targetsInto (Z.internalDebits++back) Q x).length≤backgroundForward
  forwardTiny : 1000000*backgroundForward≤size
  degree : ∀ x∈W,(targetsInto (Z.internalDebits++back) W x).length≤backgroundDegree
  reverse : ∀ x∈Q,10^100*(targetsInto (Z.internalDebits++back) W x).length≤size
  head : ∀ x∈Q,baseHeads x≤10^33*size
  passive : ∀ i∈ix,∀ u∈(A.date i).aux, (A.image i).image u∉Q→
    let x := (A.image i).image u
    x∉W ∧ (targetsInto (Z.internalDebits++back) W x).length+forestLoad fixed x≤size/10^40
  degreeStop0 : 0<tariff.degreeStop
  tipStop0 : 0<tariff.tipStop
  degreeRoom : ∀ i∈ix,∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump
  tipRoom : ∀ i∈ix,∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump
  large : ∀ i∈ix,2≤(trees i).size

structure NativeLoop (size d : Nat) (fixed : List (Fin N×Nat))
    (left : List (Fin k)) (world : Z.HeavyWorld k) where
  guard : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads (10^200)
     degreeOther tipOther left world
  quotas : NativeReserve Z A size d guard
  sameFixed : (NativeGuard.passiveBill Q W guard.physical.rows).Perm fixed
  clean : left.Nodup

namespace TracedRun
variable {A : Z.HeavyDateRoster trees} {floor : Nat}
noncomputable def tipDeltas : {I : List (Fin k)}→{start stop : Z.HeavyWorld k}→
    TracedRun Z A C Q W floor I start stop→List (Fin N×Nat)
  | _,_,_,.done _ => []
  | i::_,_,_,.add _ row tail =>
    (prepay (row.paid.newOriginal Z) W (tipCount (trees i)))++tipDeltas tail

noncomputable def degreeDeltas : {I : List (Fin k)}→{start stop : Z.HeavyWorld k}→
    TracedRun Z A C Q W floor I start stop→List (Fin N×Nat)
  | _,_,_,.done _ => []
  | i::_,_,_,.add _ row tail =>
    (prepay (row.paid.newOriginal Z) W (trees i).coreGraph.degree)++degreeDeltas tail

end TracedRun

open NativeGuard in
noncomputable def rates_at_native {size d a μ : Nat} {aux : Fin k→List (Fin N×Nat)}
    {ix pending : List (Fin k)} {fixed : List (Fin N×Nat)} {world : Z.HeavyWorld k}
    (Gm : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    (sc : NativeMarchScales Z A (C:=C) (Q:=Q) (W:=W) (back:=back)
      (tariff:=tariff) (baseHeads:=baseHeads) size ix fixed)
    (dsmall : d≤size) (i : Fin k) (im : i∈ix)
    (whole : NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
      (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed pending world)
    (current : ActualHeavyDateState Z A size C (schedule Z A ix) aux (i::left) world) :
    VisibleWorldRates Z A size Q W world i := by
  let stock := whole.guard
  have budget : 5*(stock.mask Z A size).length≤W.length :=
    whole.quotas.mask_room Z A Gm.big dsmall sc.degreeStop0 sc.tipStop0 sc.bank
  have headLoad (x : Fin N) (xm : x∈Q) : baseHeads x+world.loads x≤10^41*size := by
    have b := sc.head x xm
    have l := (stored_heavy_bounds Z A Gm current).1 x
    calc
      baseHeads x+world.loads x≤10^33*size+10031*size := Nat.add_le_add b l
      _ = (10^33+10031)*size := (Nat.add_mul _ _ _).symm
      _ ≤ 10^41*size := Nat.mul_le_mul_right _ (by decide +kernel)
  have fixedPrice (u : Fin (trees i).order) (um : u∈(A.date i).aux)
      (off : (A.image i).image u∉Q) :
      (targetsInto (Z.internalDebits++world.paid) W ((A.image i).image u)).length≤size/10^40 := by
    obtain ⟨nw,fits⟩ := sc.passive i im u um off
    have pay := stock.passive_rate Z A off nw
    rw [DonorMeters.forestLoad_perm whole.sameFixed] at pay
    exact Nat.le_trans pay fits
  have fLoss : size/10^90≤size/10^40 := by
    apply (Nat.le_div_iff_mul_le (by decide +kernel)).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide +kernel : 10^40≤10^90)) (Nat.div_mul_le_self _ _)
  exact stock.visible_rates Z A Gm i (sc.cap i) (sc.core i) sc.maxDonorLoss (size/10^40)
    sc.backgroundForward sc.backgroundDegree sc.band sc.bank (sc.coreFits i im) (sc.injectFits i im)
    budget sc.donorLoss (Nat.le_refl _) sc.off sc.qND sc.wND (sc.visible i im) (sc.localCore i im)
    (sc.localCap i im) sc.forward sc.forwardTiny sc.degree sc.degreeFits sc.reverse rfl headLoad
    sc.reverseFits fLoss fixedPrice current.wholeDonor
open NativeGuard in
set_option maxHeartbeats 2300000 in
theorem run_native_heavy_books {size d a μ : Nat} {aux : Fin k→List (Fin N×Nat)}
    {ix rest : List (Fin k)} {fixed : List (Fin N×Nat)} {start : Z.HeavyWorld k}
    (Gm : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    (sc : NativeMarchScales Z A (C:=C) (Q:=Q) (W:=W) (back:=back)
      (tariff:=tariff) (baseHeads:=baseHeads) size ix fixed)
    (dsmall : d≤size)
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux ix start)
    (startGuard : NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
      (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed (ix++rest) start) :
    ∃ stop : Z.HeavyWorld k,
      ∃ trace : TracedRun Z A C Q W (size*333/1000) ix start stop,
      Nonempty (ActualHeavyDateState Z A size C (schedule Z A ix) aux [] stop) ∧
      ∃ last : NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
        (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed rest stop,
      last.guard.tipBook.Perm (trace.tipDeltas Z++startGuard.guard.tipBook) ∧
      last.guard.degreeBook.Perm (trace.degreeDeltas Z++startGuard.guard.degreeBook) := by
  have go (left : List (Fin k)) (subset : left⊆ix) (start : Z.HeavyWorld k)
      (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux left start)
      (guard : NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
        (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed (left++rest) start) :
      ∃ stop : Z.HeavyWorld k,∃ trace : TracedRun Z A C Q W (size*333/1000) left start stop,
        Nonempty (ActualHeavyDateState Z A size C (schedule Z A ix) aux [] stop) ∧
        ∃ last : NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
          (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed rest stop,
          last.guard.tipBook.Perm (trace.tipDeltas Z++guard.guard.tipBook) ∧
          last.guard.degreeBook.Perm (trace.degreeDeltas Z++guard.guard.degreeBook) := by
    induction left generalizing start with
    | nil => exact ⟨start,.done start,⟨P⟩,guard,.refl _,.refl _⟩
    | cons i pending ih =>
      have im := subset List.mem_cons_self
      have nd : (i::(pending++rest)).Nodup := guard.clean
      have no : i∉pending++rest := (List.nodup_cons.mp nd).1
      let rate := rates_at_native Z A Gm sc dsmall i im guard P
      obtain ⟨row,⟨next⟩⟩ := spend_visible_date Z A Gm i pending im
        (fun h=>no (List.mem_append_left _ h)) start P rate
      obtain ⟨book,quota,fixedEq,degreeEq,tipEq⟩ :=
        NativeReserve.advanceHeavyBooks Z A guard.guard guard.quotas no sc.off row (sc.large i im)
          (sc.degreeRoom i im) (sc.tipRoom i im)
      let gate := NativeLoop.mk book quota (fixedEq.trans guard.sameFixed) ((List.nodup_cons.mp nd).2)
      obtain ⟨stop,tail,next',last,tipRead,degreeRead⟩ :=
        ih (fun _ h=>subset (List.mem_cons_of_mem _ h)) _ next gate
      refine ⟨stop,.add rate.wBan row tail,next',last,?_,?_⟩
      · change last.guard.tipBook.Perm
          (((TracedRun.add rate.wBan row tail).tipDeltas Z)++guard.guard.tipBook)
        change last.guard.tipBook.Perm (tail.tipDeltas Z++book.tipBook) at tipRead
        rw [tipEq] at tipRead
        simp only [TracedRun.tipDeltas,List.append_assoc]
        let b := prepay (row.paid.newOriginal Z) W (tipCount (trees i))
        have comm : (tail.tipDeltas Z++(b++guard.guard.tipBook)).Perm
            (b++(tail.tipDeltas Z++guard.guard.tipBook)) := by
          rw [←List.append_assoc,←List.append_assoc]
          exact (List.perm_append_comm (l₁:=tail.tipDeltas Z) (l₂:=b)).append_right _
        exact tipRead.trans comm
      · change last.guard.degreeBook.Perm (tail.degreeDeltas Z++book.degreeBook) at degreeRead
        rw [degreeEq] at degreeRead
        simp only [TracedRun.degreeDeltas,List.append_assoc]
        let b := prepay (row.paid.newOriginal Z) W (trees i).coreGraph.degree
        have comm : (tail.degreeDeltas Z++(b++guard.guard.degreeBook)).Perm
            (b++(tail.degreeDeltas Z++guard.guard.degreeBook)) := by
          rw [←List.append_assoc,←List.append_assoc]
          exact (List.perm_append_comm (l₁:=tail.degreeDeltas Z) (l₂:=b)).append_right _
        exact degreeRead.trans comm
  exact go ix (List.Subset.refl _) start P startGuard

open NativeGuard in
set_option maxHeartbeats 2300000 in
theorem run_native_heavy {size d a μ : Nat} {aux : Fin k→List (Fin N×Nat)}
    {ix rest : List (Fin k)} {fixed : List (Fin N×Nat)} {start : Z.HeavyWorld k}
    (Gm : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    (sc : NativeMarchScales Z A (C:=C) (Q:=Q) (W:=W) (back:=back)
      (tariff:=tariff) (baseHeads:=baseHeads) size ix fixed)
    (dsmall : d≤size)
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux ix start)
    (startGuard : NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
      (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed (ix++rest) start) :
    ∃ stop : Z.HeavyWorld k,
      Nonempty (TracedRun Z A C Q W (size*333/1000) ix start stop) ∧
      Nonempty (ActualHeavyDateState Z A size C (schedule Z A ix) aux [] stop) ∧
      Nonempty (NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
        (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed rest stop) := by
  let guard := fun I world=>Nonempty (NativeLoop Z A (C:=C) (W:=W) (before:=before) (back:=back) (tariff:=tariff)
    (baseHeads:=baseHeads) (degreeOther:=degreeOther) (tipOther:=tipOther) size d fixed (I++rest) world)
  apply march_visible_dates Z A Gm guard _ ix (List.Subset.refl _) (List.nodup_append.mp startGuard.clean).1 start P ⟨startGuard⟩
  intro i pending world im held current
  obtain ⟨whole⟩ := held
  let stock := whole.guard
  have budget : 5*(stock.mask Z A size).length≤W.length :=
    whole.quotas.mask_room Z A Gm.big dsmall sc.degreeStop0 sc.tipStop0 sc.bank
  have headLoad (x : Fin N) (xm : x∈Q) : baseHeads x+world.loads x≤10^41*size := by
    have b := sc.head x xm
    have l := (stored_heavy_bounds Z A Gm current).1 x
    calc
      baseHeads x+world.loads x≤10^33*size+10031*size := Nat.add_le_add b l
      _ = (10^33+10031)*size := (Nat.add_mul _ _ _).symm
      _ ≤ 10^41*size := Nat.mul_le_mul_right _ (by decide +kernel)
  have fixedPrice (u : Fin (trees i).order) (um : u∈(A.date i).aux)
      (off : (A.image i).image u∉Q) :
      (targetsInto (Z.internalDebits++world.paid) W ((A.image i).image u)).length≤size/10^40 := by
    obtain ⟨nw,fits⟩ := sc.passive i im u um off
    have pay := stock.passive_rate Z A off nw
    rw [DonorMeters.forestLoad_perm whole.sameFixed] at pay
    exact Nat.le_trans pay fits
  have fLoss : size/10^90≤size/10^40 := by
    apply (Nat.le_div_iff_mul_le (by decide +kernel)).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide +kernel : 10^40≤10^90)) (Nat.div_mul_le_self _ _)
  let rate := stock.visible_rates Z A Gm i (sc.cap i) (sc.core i) sc.maxDonorLoss (size/10^40)
    sc.backgroundForward sc.backgroundDegree sc.band sc.bank (sc.coreFits i im) (sc.injectFits i im)
    budget sc.donorLoss (Nat.le_refl _) sc.off sc.qND sc.wND (sc.visible i im) (sc.localCore i im)
    (sc.localCap i im) sc.forward sc.forwardTiny sc.degree sc.degreeFits sc.reverse rfl headLoad
    sc.reverseFits fLoss fixedPrice current.wholeDonor
  refine ⟨rate,?_⟩
  intro row
  have nd : (i::(pending++rest)).Nodup := whole.clean
  obtain ⟨out,quota,passive⟩ := NativeReserve.advanceHeavyAll Z A stock whole.quotas
    (List.nodup_cons.mp nd).1 sc.off row (sc.large i im) (sc.degreeRoom i im) (sc.tipRoom i im)
  exact ⟨⟨out,quota,passive.trans whole.sameFixed,(List.nodup_cons.mp nd).2⟩⟩

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
