module
public import BHPT.SmallCoreExceptionalHeavyVisibleMarch

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
variable {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}

theorem dated_only_aux (i : Fin k) (safe : ∀ u∈(A.date i).donors,(A.image i).image u∈W)
    (apart : ∀ y∈W,y∉Q) :
    ∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux := by
  intro u hu inQ
  change u∈(A.date i).done.map Prod.fst++(A.date i).aux at hu
  rw [(A.date i).done_names] at hu
  rcases List.mem_append.mp hu with dn|aux
  · exact False.elim (apart _ (safe u dn) inQ)
  · exact aux

abbrev CreditTag (k w : Nat) (Q : List (Fin w)) := Fin k×DonorMeters.PhysicalCreditRow Q

/-- Every physically spent edge still has one owner. The native
background is unchanged and the original heavy row is replaced at
its own key when, and only when, its later source names are placed. -/
structure PhysicalGuard (C : Fin 3→List (Fin N)) (Q W : List (Fin N))
    (before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux)
    (back : List (Edge N)) (left : List (Fin k)) (world : Z.HeavyWorld k) where
  rows : List (CreditTag k N Q)
  keys : (rows.map Prod.fst).Nodup
  unseated : ∀ i∈left,(i,HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i))∈rows
  physical : world.paid.Perm (back++rows.flatMap (fun r=>r.2.debit))
  budget : world.meter.incidences.Perm (rows.flatMap (fun r=>r.2.charges W))

namespace PhysicalGuard
variable {before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
    {back : List (Edge (m+1+p))} {left : List (Fin k)} {world : Z.HeavyWorld k}

theorem actual_rate (Gd : PhysicalGuard Z A C Q W before back left world)
    (internal : ∀ x∈W,(targetsInto (Z.internalDebits++back) Q x).length≤backRate)
    (caps : world.meter.Caps size p) :
    ∀ x∈W,(targetsInto (Z.internalDebits++world.paid) Q x).length≤backRate+size/10000 := by
  have paid := Gd.physical.append_left Z.internalDebits
  rw [←List.append_assoc] at paid
  have flat {α : Type} (f : DonorMeters.PhysicalCreditRow Q→List α) :
      (Gd.rows.map Prod.snd).flatMap f=Gd.rows.flatMap (fun r=>f r.2) := by
    rw [List.flatMap_map]
  have reading := DonorMeters.physical_credit_ledger (Gd.rows.map Prod.snd)
    (Z.internalDebits++back) (Z.internalDebits++world.paid) world.meter
    (by rwa [flat]) (by rw [flat]; exact Gd.budget)
  intro x xW
  have fit := (DonorMeters.donor_stop_bounds caps).1 x
  exact Nat.le_trans (reading x xW) (Nat.add_le_add (internal x xW) (by omega))

set_option maxHeartbeats 2000000 in
theorem replaceCreditMeasuredFamily {i : Fin k} {I : List (Fin k)}
    (Gd : PhysicalGuard Z A C Q W before back (i::I) world)
    (fresh : i∉I) (later : Z.HeavyWorld k) (next : DonorMeters.PhysicalCreditRow Q)
    (extra : List (Edge N)) (delta : List (Fin N×Nat))
    (tape : later.paid.Perm (world.paid++extra))
    (meter : later.meter.incidences.Perm (delta++world.meter.incidences))
    (pay : ((HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)).debit++extra).Perm next.debit)
    (charge : (next.charges W).Perm (delta++(HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)).charges W))
    {good : CreditTag k N Q→Prop}
    (valid : ∀ t∈Gd.rows,good t) (newGood : good (i,next))
    {τ : Type} (read : τ→DonorMeters.PhysicalCreditRow Q→List (Fin N×Nat)) (freshRead : τ→List (Fin N×Nat))
    (addRead : ∀ key,(read key next).Perm (freshRead key++read key (HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)))) :
    ∃ out : PhysicalGuard Z A C Q W before back I later,
      (∀ t∈out.rows,good t) ∧
      ∀ key,(out.rows.flatMap (fun r=>read key r.2)).Perm (freshRead key++Gd.rows.flatMap (fun r=>read key r.2)) := by
  let old := HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)
  obtain ⟨L,K,h⟩ := List.append_of_mem (Gd.unseated i List.mem_cons_self)
  have keys : ((L++(i,next)::K).map Prod.fst).Nodup := by
    have r := Gd.keys
    rw [h] at r
    simpa only [List.map_append,List.map_cons] using r
  have state (j : Fin k) (jm : j∈I) :
    (j,HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C j) (before j))∈(L++(i,next)::K) := by
    have r := Gd.unseated j (List.mem_cons_of_mem _ jm)
    rw [h] at r
    rcases List.mem_append.mp r with l|t
    · exact List.mem_append_left _ l
    · rcases List.mem_cons.mp t with eq|mem
      · have e : j=i := congrArg Prod.fst eq
        exact False.elim (fresh (e ▸ jm))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  let LP := L.flatMap (fun x=>x.2.debit)
  let KP := K.flatMap (fun x=>x.2.debit)
  let LC := L.flatMap (fun x=>x.2.charges W)
  let KC := K.flatMap (fun x=>x.2.charges W)
  refine ⟨⟨L++(i,next)::K,keys,state,?_,?_⟩,?_,?_⟩
  · have priorEq := (tape.trans ((h ▸ Gd.physical).append_right extra))
    have front : later.paid.Perm (((back++LP++old.debit)++KP)++extra) := by
      simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using priorEq
    have move : (((back++LP++old.debit)++KP)++extra).Perm (((back++LP++old.debit)++extra)++KP) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=KP) (l₂:=extra)).append_left (back++LP++old.debit)
    have replace : (((back++LP++old.debit)++extra)++KP).Perm ((back++LP++next.debit)++KP) := by
      simpa only [List.append_assoc] using (pay.append_right KP).append_left (back++LP)
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using front.trans (move.trans replace)
  · have priorEq := meter.trans ((h ▸ Gd.budget).append_left delta)
    have front : later.meter.incidences.Perm (delta++LC++old.charges W++KC) := by
      simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using priorEq
    have move : (delta++LC++old.charges W++KC).Perm (LC++delta++old.charges W++KC) := by
      exact ((List.perm_append_comm (l₁:=delta) (l₂:=LC)).append_right (old.charges W)).append_right KC
    have replace : (LC++delta++old.charges W++KC).Perm (LC++next.charges W++KC) := by
      simpa only [List.append_assoc] using (charge.symm.append_right KC).append_left LC
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using front.trans (move.trans replace)

  · intro row hm
    rcases List.mem_append.mp hm with left|right
    · exact valid row (h.symm ▸ List.mem_append_left _ left)
    · rcases List.mem_cons.mp right with e|rest
      · exact e.symm ▸ newGood
      · exact valid row (h.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rest))
  · intro key
    change ((L++(i,next)::K).flatMap (fun r=>read key r.2)).Perm (freshRead key++Gd.rows.flatMap (fun r=>read key r.2))
    rw [h]
    let a := L.flatMap (fun r=>read key r.2)
    let b := K.flatMap (fun r=>read key r.2)
    change (L++(i,next)::K).flatMap (fun r=>read key r.2) |>.Perm _
    have step : (a++read key next++b).Perm (a++freshRead key++read key old++b) := by
      simpa only [List.append_assoc] using ((addRead key).append_right b).append_left a
    have mv : (a++freshRead key++read key old++b).Perm (freshRead key++a++read key old++b) :=
      ((List.perm_append_comm (l₁:=a) (l₂:=freshRead key)).append_right (read key old)).append_right b
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using step.trans mv

set_option maxHeartbeats 2000000 in
theorem replaceCreditMeasured {i : Fin k} {I : List (Fin k)}
    (Gd : PhysicalGuard Z A C Q W before back (i::I) world)
    (fresh : i∉I) (later : Z.HeavyWorld k) (next : DonorMeters.PhysicalCreditRow Q)
    (extra : List (Edge N)) (delta : List (Fin N×Nat))
    (tape : later.paid.Perm (world.paid++extra))
    (meter : later.meter.incidences.Perm (delta++world.meter.incidences))
    (pay : ((HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)).debit++extra).Perm next.debit)
    (charge : (next.charges W).Perm (delta++(HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)).charges W))
    {good : CreditTag k N Q→Prop}
    (valid : ∀ t∈Gd.rows,good t) (newGood : good (i,next))
    (read : DonorMeters.PhysicalCreditRow Q→List (Fin N×Nat)) (freshRead : List (Fin N×Nat))
    (addRead : (read next).Perm (freshRead++read (HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)))) :
    ∃ out : PhysicalGuard Z A C Q W before back I later,
      (∀ t∈out.rows,good t) ∧
      (out.rows.flatMap (fun r=>read r.2)).Perm (freshRead++Gd.rows.flatMap (fun r=>read r.2)) := by
  obtain ⟨out,ok,tracks⟩ := replaceCreditMeasuredFamily Z A Gd fresh later next extra delta tape meter pay charge
    valid newGood (fun (_ : Unit)=>read) (fun _=>freshRead) (fun _=>addRead)
  exact ⟨out,ok,tracks ()⟩

set_option maxHeartbeats 2000000 in
theorem replaceCredit {i : Fin k} {I : List (Fin k)}
    (Gd : PhysicalGuard Z A C Q W before back (i::I) world)
    (fresh : i∉I) (later : Z.HeavyWorld k) (next : DonorMeters.PhysicalCreditRow Q)
    (extra : List (Edge N)) (delta : List (Fin N×Nat))
    (tape : later.paid.Perm (world.paid++extra))
    (meter : later.meter.incidences.Perm (delta++world.meter.incidences))
    (pay : ((HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)).debit++extra).Perm next.debit)
    (charge : (next.charges W).Perm (delta++(HeavyDatedJob.Receipt.creditBefore Z (J:=jobs Z A C i) (before i)).charges W)) :
    Nonempty (PhysicalGuard Z A C Q W before back I later) := by
  obtain ⟨out,_,_⟩ := replaceCreditMeasured Z A Gd fresh later next extra delta tape meter pay charge
    (good:=fun _=>True) (fun _ _=>trivial) trivial (fun _=>[]) [] (.refl [])
  exact ⟨out⟩

set_option maxHeartbeats 2000000 in
theorem advance {i : Fin k} {I : List (Fin k)} {wBan : List (Fin N)} {floor : Nat}
    (Gd : PhysicalGuard Z A C Q W before back (i::I) world)
    (fresh : i∉I) (off : ∀ x∈W,x∉Q)
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (wBan:=wBan) (i:=i) (B:=world.pairs) (S:=world.loads) (floor:=floor)) :
    let r := row.paid
    Nonempty (PhysicalGuard Z A C Q W before back I
      ⟨r.after,r.march,r.nextBook,final world.loads r.bill,r.nextMeter Z world.meter⟩) := by
  exact replaceCredit Z A Gd fresh _ (HeavyDatedJob.Receipt.creditAfter Z row.paid (before i) off)
    _ _ row.paid.exact (.refl _)
    (HeavyDatedJob.Receipt.credit_debit_perm Z row.paid (before i) off)
    (HeavyDatedJob.Receipt.credit_charge_perm Z row.paid (before i) off)

end PhysicalGuard
end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
