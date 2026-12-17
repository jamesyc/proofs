module
public import BHPT.PathCaseMultiplicityMixedDates
public import BHPT.PathCaseMultiplicityReserveCover

@[expose] public section

namespace BHPT.PathCase
open Coins Nibble AtomPrep
variable {j k J v : Nat}

theorem ask_origin (dates : Fin k→Fin (J+1)) (owner : Fin k→Fin j)
    (label : Fin k→Fin v) (a : Fin j) (z : Fin v) (h : reserveAsk dates owner label a=some z) :
    ∃ i,(dates i).val=J ∧ owner i=a ∧ label i=z := by
  unfold reserveAsk at h
  let L := (reserveDates dates).filter (fun t=>decide (owner t=a))
  change L.head?.map label=some z at h
  cases e : L with
  | nil => simp [e] at h
  | cons i I =>
    have now : i∈L := by rw [e]; exact List.mem_cons_self ..
    obtain ⟨b,f⟩ := List.mem_filter.mp now
    have jle := of_decide_eq_true (List.mem_filter.mp b).2
    refine ⟨i,by have a := (dates i).isLt; omega,of_decide_eq_true f,?_⟩
    simpa only [e,List.head?_cons,Option.map_some,Option.some.injEq] using h

variable {n m : Nat} {G : Hypergraph n m} {ι : Type} {B N K : Nat}
  {Rows : List (TrackedRow n m)} {L : List ι}
  {T : ι→ProductTest n m} {U : ι→List (Fin n)} {s lam r u t rb tb : Rat}
  (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)
variable {g M rk : Nat} {F : Fin j→AtomTemplate v g} {V : List (AtomChoice F)} {p q : Rat}
  (R : ReserveFactory (G:=G) V M rk p q)

theorem chosen_dates_admit {pOrd : Rat} (p0 : 0≤pOrd) (D : C.DemandBook k pOrd)
    (owner : Fin k→Fin j) (label : Fin k→Fin v)
    (Z : List (History G)×Rat) (H : List (BackupSnapshot V (R.unpaid Z.1) M)×Rat)
    (y : BackupSnapshot V (R.unpaid Z.1) M) (yLast : H.1.getLast?=some y)
    (succ : passes (C.steps.map BoundedStep.guard) Z.1=true)
    (mem : H∈histories (((R.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (R.start Z.1))
    (dates : Fin k→Fin (J+1))
    (see : ∀ i (d : Fin J),(dates i).val=d.val→traceUse (D.coordinates i) Z.1 d.val=true)
    (res : ∀ i,(dates i).val=J→∃ t∈y.paid.paid,t.1=owner i ∧ label i∈t.2.slots) :
    let O := C.datedSteps p0 (C.selectOrdinary D dates) (dateRoster dates) (date_roster_length dates)
    let ask := reserveAsk dates owner label
    passes (O.map BoundedStep.guard) Z.1=true ∧
      passes (((R.plan Z.1).steps ask).map BoundedStep.guard) H.1=true := by
  refine ⟨?_,?_⟩
  · apply C.dated_cover p0 (C.selectOrdinary D dates) Z.1 succ (dateRoster dates) (date_roster_length dates)
    intro d a ha
    have when := of_decide_eq_true (List.mem_filter.mp ha).2
    have e : dateAt (dateRoster dates) (date_roster_length dates) a=dateSlot dates a := by
      rw [dateAt,List.get_eq_getElem]
      simp only [dateRoster,List.getElem_ofFn]
      exact congrArg (dateSlot dates) (Fin.ext rfl)
    rw [e] at when
    exact see ((plainDates dates).get a) d (congrArg Fin.val when)
  · apply (R.plan Z.1).reserve_cover (reserveAsk dates owner label) H mem y yLast
    intro a z az
    obtain ⟨i,di,own,y⟩ := ask_origin dates owner label a z az
    rw [←own,←y]
    exact res i di

theorem actual_mixed_label_dates {pOrd : Rat} (p0 : 0≤pOrd) (D : C.DemandBook k pOrd)
    (owner : Fin k→Fin j) (label : Fin k→Fin v)
    (Z : List (History G)×Rat) (H : List (BackupSnapshot V (R.unpaid Z.1) M)×Rat)
    (z : History G) (zLast : Z.1.getLast?=some z)
    (y : BackupSnapshot V (R.unpaid Z.1) M) (yLast : H.1.getLast?=some y)
    (zMem : Z∈histories (C.steps.map BoundedStep.trial) (initial G,[]))
    (succ : passes (C.steps.map BoundedStep.guard) Z.1=true)
    (mem : H∈histories (((R.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (R.start Z.1))
    (owns : ∀ i,(∃ e∈z.1.matching,e∈D.coordinates i) ∨
      (∃ t∈y.paid.paid,t.1=owner i ∧ label i∈t.2.slots)) :
    ∃ time∈labelTuples (J+1) k,∃ len : time.length=k,
      let dates := dateAt time len
      let O := C.datedSteps p0 (C.selectOrdinary D dates) (dateRoster dates) (date_roster_length dates)
      let ask := reserveAsk dates owner label
      passes (O.map BoundedStep.guard) Z.1=true ∧
        passes (((R.plan Z.1).steps ask).map BoundedStep.guard) H.1=true := by
  classical
  let Q (i : Fin k) (d : Fin (J+1)) : Prop :=
    (∀ o : Fin J,d.val=o.val→traceUse (D.coordinates i) Z.1 o.val=true) ∧
    (d.val=J→∃ t∈y.paid.paid,t.1=owner i ∧ label i∈t.2.slots)
  have make (i) : ∃ d,Q i d := by
    rcases owns i with h|h
    · obtain ⟨e,he,inC⟩ := h
      obtain ⟨a,when⟩ := C.actual_date Z zMem z zLast e he _ inC
      let d : Fin (J+1) := ⟨a.val,by have h := a.isLt; omega⟩
      refine ⟨d,fun o e=>?_,fun e=>?_⟩
      · change a.val=o.val at e
        rw [←e]
        exact when
      · exact False.elim (Nat.ne_of_lt a.isLt e)
    · refine ⟨Fin.last J,fun o e=>?_,fun _=>h⟩
      exact False.elim (Nat.ne_of_lt o.isLt e.symm)
  let d := fun i=>Classical.choose (make i)
  let time := List.ofFn d
  have len : time.length=k := List.length_ofFn
  have agree (i : Fin k) : dateAt time len i=d i := by
    rw [dateAt,List.get_eq_getElem]
    simp only [time,List.getElem_ofFn,Fin.val_cast]
  refine ⟨time,len ▸ label_tuple_complete time,len,?_⟩
  apply chosen_dates_admit C R p0 D owner label Z H y yLast succ mem (dateAt time len)
  · intro i o h
    rw [agree] at h
    exact (Classical.choose_spec (make i)).1 o h
  · intro i h
    rw [agree] at h
    exact (Classical.choose_spec (make i)).2 h

theorem directed_hit_cap {pOrd : Rat} (rate0 : 0≤pOrd) (p0 : 0≤p) (rate : 2*p≤pOrd)
    (D : C.DemandBook k pOrd) (owner : Fin k→Fin j) (inj : ∀ a b,owner a=owner b→a=b)
    (label : Fin k→Fin v)
    (hit : (Σ z : List (History G),List (BackupSnapshot V (R.unpaid z) M))→Bool)
    (owns : ∀ Z H, Z∈histories (C.steps.map BoundedStep.trial) (initial G,[]) →
      H∈histories (((R.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (R.start Z.1) →
      hit ⟨Z.1,H.1⟩=true →
      ∃ z y,Z.1.getLast?=some z ∧ H.1.getLast?=some y ∧
        passes (C.steps.map BoundedStep.guard) Z.1=true ∧
        (∀ i,(∃ e∈z.1.matching,e∈D.coordinates i) ∨
          (∃ t∈y.paid.paid,t.1=owner i ∧ label i∈t.2.slots))) :
    weightedEvent (R.experiment C (initial G,[])) hit≤(((J+1:Nat):Rat)*pOrd)^k := by
  classical
  let H := R.experiment C (initial G,[])
  let I := labelTuples (J+1) k
  let covers (time : List (Fin (J+1)))
      (z : Σ w : List (History G),List (BackupSnapshot V (R.unpaid w) M)) : Bool :=
    if len : time.length=k then
      let dates := dateAt time len
      let O := C.datedSteps rate0 (C.selectOrdinary D dates) (dateRoster dates) (date_roster_length dates)
      let ask := reserveAsk dates owner label
      passes (O.map BoundedStep.guard) z.1 && passes (((R.plan z.1).steps ask).map BoundedStep.guard) z.2
    else false
  have nn (z : (Σ w : List (History G),List (BackupSnapshot V (R.unpaid w) M))×Rat) (hz : z∈H) :
      0≤z.2 := by
    unfold H ReserveFactory.experiment jointOutcomes at hz
    refine bind_nonnegative _ _ ?_ ?_ z hz
    · intro a ha
      apply histories_nonnegative _ _ _ a ha
      intro t ht S z hz
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
      exact q.nonnegative S z hz
    · intro Z hZ a ha
      apply histories_nonnegative _ _ _ a ha
      intro t ht S z hz
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
      exact q.nonnegative S z hz
  have cover (z : (Σ w : List (History G),List (BackupSnapshot V (R.unpaid w) M))×Rat)
      (hz : z∈H) (h : hit z.1=true) : (I.any (fun d=>covers d z.1))=true := by
    obtain ⟨Z,hZ,hW⟩ := List.mem_flatMap.mp hz
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hW
    obtain ⟨z,y,zl,yl,ok,has⟩ := owns Z A hZ hA h
    obtain ⟨time,ti,len,pass⟩ := actual_mixed_label_dates C R rate0 D owner label Z A z zl y yl hZ ok hA has
    exact List.any_eq_true.mpr ⟨time,ti,by simpa only [covers,dite_eq_left len,Bool.and_eq_true_iff] using pass⟩
  have each (d : List (Fin (J+1))) (hd : d∈I) : weightedEvent H (covers d)≤pOrd^k := by
    have len := label_tuple_length hd
    simp only [covers,dite_eq_left len]
    exact mixed_dates_pay_once C R (initial G,[]) rate0 p0 D (dateAt d len) owner inj label rate
  let obs := fun z=>I.any (fun d=>covers d z)
  apply Rat.le_trans (weighted_event_mono H nn hit obs cover)
  apply Rat.le_trans (weighted_event_union H nn I covers)
  have a := rat_sum_map_le I _ (fun _=>pOrd^k) each
  simpa only [rat_sum_const,I,label_tuple_count,Rat.natCast_pow,rat_power_mul] using a

end BHPT.PathCase
