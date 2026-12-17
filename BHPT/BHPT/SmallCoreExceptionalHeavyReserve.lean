module
public import BHPT.SmallCoreExceptionalHeavyCertifiedLoads

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open Assisted DiffuseOwner ExceptionalSelected ExceptionalSpread RegularGreedy Regular.Layout.SpreadMarch
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
variable {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}
variable {before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
    {back : List (Edge (m+1+p))} {left : List (Fin k)} {world : Z.HeavyWorld k}
variable {tariff : GuardTariffs} {baseHeads : Fin (m+1+p)→Nat} {hSlope : Nat}
variable {degreeOther tipOther : List (Fin (m+1+p)×Nat)}

def futureIncidence (A : Z.HeavyDateRoster trees) (C : Fin 3→List (Fin N)) (i : Fin k) :=
  mass ((jobs Z A C i).originalSelected++(jobs Z A C i).originalAux) (trees i).coreGraph.degree

def futureSelection (A : Z.HeavyDateRoster trees) (C : Fin 3→List (Fin N)) (i : Fin k) :=
  mass (jobs Z A C i).originalSelected (tipCount (trees i))

theorem doubled_donor_mask_room (B : DonorMeters N) (m p d : Nat)
    (big : 1000000≤m) (dSmall : d≤m)
    (inc : 10000000000*mass B.incidences Prod.snd≤m*m)
    (selected : mass B.selectedChildren Prod.snd≤20018*m*m)
    (spread : mass B.spreadChildren Prod.snd≤101*p*d) :
    5*(B.ban m p).length≤m := by
  let u := (busyForest B.incidences (m/100000)).length
  let v := (busyForest B.selectedChildren (1000000*m)).length
  have mp : 0<m := by omega
  have d0 : m≤200000*(m/100000) := by omega
  have iu := Nat.le_trans (busyForest_count B.incidences (m/100000))
     (Nat.le_refl (mass B.incidences Prod.snd))
  have u' : 50000*u≤m := by
    have k := Nat.mul_le_mul_right u d0
    have h := Nat.mul_le_mul_left 10000000000 iu
    have one : 10000000000*(m/100000*u)≤m*m := Nat.le_trans h inc
    have h2 := Nat.mul_le_mul_left 200000 one
    have h3 := Nat.mul_le_mul_left 10000000000 k
    have z : m*(50000*u)≤m*m := by
      apply (Nat.mul_le_mul_left_iff (by decide : 0<200000)).mp
      calc
        200000*(m*(50000*u)) = 10000000000*(m*u) := by
          rw [←Nat.mul_assoc m 50000 u,←Nat.mul_assoc]
          rw [Nat.mul_left_comm 200000 m 50000]
          have e : (200000:Nat)*50000=10000000000 := by decide
          rw [e]; ac_rfl
        _ ≤ 10000000000*(200000*(m/100000)*u) := h3
        _ = 200000*(10000000000*(m/100000*u)) := by ac_rfl
        _ ≤ 200000*(m*m) := h2
    exact (Nat.mul_le_mul_left_iff mp).mp z
  have v' : 1000000*v≤20018*m := by
    have n := Nat.le_trans (busyForest_count B.selectedChildren (1000000*m)) selected
    change (1000000*m)*v≤20018*m*m at n
    apply (Nat.mul_le_mul_left_iff mp).mp
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using n
  unfold DonorMeters.ban
  by_cases pp : p=0
  · rw [ite_eq_left pp,List.append_nil,List.length_append]
    change 5*(u+v)≤m
    omega
  · have p0 : 0<p := Nat.pos_of_ne_zero pp
    let k := (busyForest B.spreadChildren (1000*p)).length
    have k' : 1000*k≤101*d := by
      have n := Nat.le_trans (busyForest_count B.spreadChildren (1000*p)) spread
      change (1000*p)*k≤101*p*d at n
      apply (Nat.mul_le_mul_left_iff p0).mp
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using n
    rw [ite_eq_right pp,List.length_append,List.length_append]
    change 5*(u+v+k)≤m
    omega

structure NativeReserve (size spreadCount : Nat)
    (NG : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther left world) : Prop where
  degree : mass NG.degreeBook Prod.snd+mass left (fun i=>2*(trees i).coreGraph.edges.length)
    ≤tariff.degreeStop*(W.length/20)
  tips : mass NG.tipBook Prod.snd+mass left (fun i=>(trees i).size)≤tariff.tipStop*(W.length/20)
  incidence : 10000000000*(mass world.meter.incidences Prod.snd+mass left (futureIncidence Z A C))≤size*size
  selected : mass world.meter.selectedChildren Prod.snd+mass left (futureSelection Z A C)≤20018*size*size
  spread : mass world.meter.spreadChildren Prod.snd≤101*p*spreadCount

namespace NativeReserve

theorem mask_room {size d : Nat}
    {NG : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther left world}
    (P : NativeReserve Z A size d NG)
    (big : 1000000≤size) (small : d≤size)
    (degreePos : 0<tariff.degreeStop) (tipPos : 0<tariff.tipStop) (bank : 10000*size≤W.length) :
    5*(NG.mask Z A size).length≤W.length :=
  by
    have cap := doubled_donor_mask_room world.meter size p d big small
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) P.incidence)
      (Nat.le_trans (Nat.le_add_right _ _) P.selected) P.spread
    have d := tip_mask_room _ degreePos (Nat.le_trans (Nat.le_add_right _ _) P.degree)
    have t := tip_mask_room _ tipPos (Nat.le_trans (Nat.le_add_right _ _) P.tips)
    simp only [NativeGuard.mask,List.length_append]
    omega

set_option maxHeartbeats 2300000 in
/-- The common reserve ledger pays an original core suffix exactly once.
Neither the heavy chooser nor the light chooser enters this argument. -/
theorem advanceOriginalBooks {i : Fin k} {I : List (Fin k)} {size d : Nat} {later : Z.HeavyWorld k}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (quota : NativeReserve Z A size d old) (fresh : i∉I) (off : ∀ x∈W,x∉Q)
    (Nw : NativeGuard.PostNative Z (jobs Z A C i) world later Q W (old.mask Z A size))
    (meter : later.meter=(DonorMeters.originalDonors (Nw.suffix Z) W (jobs Z A C i).root
      (jobs Z A C i).originalSelected (jobs Z A C i).originalAux []).append world.meter)
    (large : 2≤(trees i).size)
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    ∃ next : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I later,
      NativeReserve Z A size d next ∧
      (NativeGuard.passiveBill Q W next.physical.rows).Perm (NativeGuard.passiveBill Q W old.physical.rows) ∧
      next.degreeBook=prepay (Nw.suffix Z) W (trees i).coreGraph.degree++old.degreeBook ∧
      next.tipBook=prepay (Nw.suffix Z) W (tipCount (trees i))++old.tipBook := by
  have debt : later.meter.incidences.Perm ((prepay (Nw.suffix Z) W
      (DonorMeters.incidenceCost (trees i) ((jobs Z A C i).originalSelected++(jobs Z A C i).originalAux)))++world.meter.incidences) := by
    rw [meter]
    exact .refl _
  obtain ⟨next,degreeBook,tipBook,passive⟩ :=
    NativeGuard.advanceOriginalAll Z A old fresh off size Nw debt degreeRoom tipRoom
  let J := jobs Z A C i
  let T := trees i
  let f := Nw.suffix Z
  let L := J.todo.map Prod.fst
  have sub : L⊆T.coreLabels := by
    intro u um
    exact J.fullCore.mem_iff.mp (HeavyDatedJob.Receipt.todo_to_live Z (J:=J) _ um)
  have nd : L.Nodup := by
    have all := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
    change (J.todo.reverse.map Prod.fst++J.old).Nodup at all
    have h := (List.nodup_append.mp all).1
    rw [List.map_reverse] at h
    exact (List.reverse_perm _).nodup_iff.mp h
  have dcap : mass (prepay f W T.coreGraph.degree) Prod.snd≤2*T.coreGraph.edges.length :=
    prepay_core_mass f W nd sub
  have tcap : mass (prepay f W (tipCount T)) Prod.snd≤T.size := by
    rw [prepay,bill_sum]
    let live := L.filter (fun u=>decide (f.image u∈W))
    have lr : live⊆T.coreLabels := fun _ h=>sub (List.mem_filter.mp h).1
    have nLive : live.Nodup := nd.filter _
    have q := mass_sub nLive ((List.nodup_finRange _).filter _) lr (tipCount T)
    have pay := tip_partition T large
    change mass (L.filter _) (tipCount T)≤mass T.coreLabels (tipCount T) at q
    exact Nat.le_trans q (by omega)
  let bill := DonorMeters.originalDonors f W J.root J.originalSelected J.originalAux []
  obtain ⟨iSmall,sSmall,pSmall⟩ := DonorMeters.original_donor_totals f W J.root J.originalSelected J.originalAux [] nd
    (List.nodup_append.mp J.marked).1 List.nodup_nil
  change mass bill.incidences Prod.snd≤futureIncidence Z A C i at iSmall
  change mass bill.selectedChildren Prod.snd≤futureSelection Z A C i at sSmall
  change mass bill.spreadChildren Prod.snd≤0 at pSmall
  refine ⟨next,⟨?_,?_,?_,?_,?_⟩,passive,degreeBook,tipBook⟩
  · rw [degreeBook,mass_append_exact]
    change mass (prepay f W T.coreGraph.degree) Prod.snd+mass old.degreeBook Prod.snd+
      mass I (fun i=>2*(trees i).coreGraph.edges.length)≤_
    have h := quota.degree
    change mass old.degreeBook Prod.snd+(2*T.coreGraph.edges.length+
      mass I (fun i=>2*(trees i).coreGraph.edges.length))≤_ at h
    omega
  · rw [tipBook,mass_append_exact]
    change mass (prepay f W (tipCount T)) Prod.snd+mass old.tipBook Prod.snd+
      mass I (fun i=>(trees i).size)≤_
    have h := quota.tips
    change mass old.tipBook Prod.snd+(T.size+mass I (fun i=>(trees i).size))≤_ at h
    omega
  · rw [meter]
    change 10000000000*(mass (bill.incidences++world.meter.incidences) Prod.snd+_)≤_
    rw [mass_append_exact]
    have h := quota.incidence
    change 10000000000*(mass world.meter.incidences Prod.snd+(futureIncidence Z A C i+mass I (futureIncidence Z A C)))≤_ at h
    omega
  · rw [meter]
    change mass (bill.selectedChildren++world.meter.selectedChildren) Prod.snd+_≤_
    rw [mass_append_exact]
    have h := quota.selected
    change mass world.meter.selectedChildren Prod.snd+(futureSelection Z A C i+mass I (futureSelection Z A C))≤_ at h
    omega
  · rw [meter]
    change mass (bill.spreadChildren++world.meter.spreadChildren) Prod.snd≤_
    rw [mass_append_exact]
    have h := quota.spread
    omega

set_option maxHeartbeats 2000000 in
theorem advanceHeavyBooks {i : Fin k} {I : List (Fin k)} {floor size d : Nat}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (quota : NativeReserve Z A size d old) (fresh : i∉I) (off : ∀ x∈W,x∉Q)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=old.mask Z A size) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor))
    (large : 2≤(trees i).size)
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    let r := row.paid
    ∃ next : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩,
      NativeReserve Z A size d next ∧
      (NativeGuard.passiveBill Q W next.physical.rows).Perm (NativeGuard.passiveBill Q W old.physical.rows) ∧
      next.degreeBook=prepay (r.newOriginal Z) W (trees i).coreGraph.degree++old.degreeBook ∧
      next.tipBook=prepay (r.newOriginal Z) W (tipCount (trees i))++old.tipBook := by
  let r := row.paid
  let later : Z.HeavyWorld k :=
    ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩
  let native : NativeGuard.PostNative Z (jobs Z A C i) world later Q W (old.mask Z A size) :=
    ⟨r.placement,r.preserved,fun u um=>(r.centers u um).1,r.donors,r.exact,
      fun x=>by rw [show later.loads x=final world.loads r.bill x from rfl,final_bill_sum,
        exact_mapped_bill r.bill _ _ _ r.readback r.charged]⟩
  exact advanceOriginalBooks Z A old quota fresh off native rfl large degreeRoom tipRoom

set_option maxHeartbeats 2000000 in
theorem advanceHeavyAll {i : Fin k} {I : List (Fin k)} {floor size d : Nat}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (quota : NativeReserve Z A size d old) (fresh : i∉I) (off : ∀ x∈W,x∉Q)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=old.mask Z A size) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor))
    (large : 2≤(trees i).size)
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    let r := row.paid
    ∃ next : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩,
      NativeReserve Z A size d next ∧
      (NativeGuard.passiveBill Q W next.physical.rows).Perm (NativeGuard.passiveBill Q W old.physical.rows) := by
  obtain ⟨next,quota,passive,_,_⟩ := advanceHeavyBooks Z A old quota fresh off row large degreeRoom tipRoom
  exact ⟨next,quota,passive⟩

set_option maxHeartbeats 2000000 in
theorem advanceHeavy {i : Fin k} {I : List (Fin k)} {floor size d : Nat}
    (old : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther (i::I) world)
    (quota : NativeReserve Z A size d old) (fresh : i∉I) (off : ∀ x∈W,x∉Q)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=old.mask Z A size) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor))
    (large : 2≤(trees i).size)
    (degreeRoom : ∀ u∈donorSites (jobs Z A C i).todo,(trees i).coreGraph.degree u≤tariff.degreeBump)
    (tipRoom : ∀ u∈donorSites (jobs Z A C i).todo,tipCount (trees i) u≤tariff.tipBump) :
    let r := row.paid
    ∃ next : NativeGuard Z A (C:=C) (Q:=Q) (W:=W) before back tariff baseHeads hSlope degreeOther tipOther I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩,
      NativeReserve Z A size d next := by
  obtain ⟨next,guard,_⟩ := advanceHeavyAll Z A old quota fresh off row large degreeRoom tipRoom
  exact ⟨next,guard⟩

end NativeReserve
end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
