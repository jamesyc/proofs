module
public import BHPT.PathCaseMultiplicityBind

@[expose] public section

namespace BHPT.PathCase
open Coins Nibble AtomPrep
variable {n v m j g : Nat} {G : Hypergraph n m} {ι : Type}
variable {J B N K : Nat} {Rows : List (TrackedRow n m)} {L : List ι}
  {T : ι→ProductTest n m} {U : ι→List (Fin n)} {s lam r u t rb tb : Rat}
variable {F : Fin j→AtomTemplate v g} {M rank : Nat} {p q : Rat}
variable (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)

structure ReserveFactory (V : List (AtomChoice F)) (M rank : Nat) (p q : Rat) where
  unpaid : List (History G)→List (Fin j)
  plan : ∀ h,NativeReserveSchedule V (unpaid h) M rank p q

namespace ReserveFactory
variable {V : List (AtomChoice F)} (R : ReserveFactory (G:=G) V M rank p q)

def start (h : List (History G)) : BackupSnapshot V (R.unpaid h) M :=
  BackupSnapshot.start V (R.unpaid h) M

noncomputable def experiment (H : History G) :
    List ((Σ z : List (History G),List (BackupSnapshot V (R.unpaid z) M))×Rat) :=
  jointOutcomes (C.steps.map BoundedStep.trial) H
    (fun h=>((R.plan h).steps (fun _=>none)).map BoundedStep.trial) R.start

noncomputable def success
    (z : Σ h : List (History G),List (BackupSnapshot V (R.unpaid h) M)) : Bool :=
  passes (C.steps.map BoundedStep.guard) z.1 &&
    passes (((R.plan z.1).steps (fun _=>none)).map BoundedStep.guard) z.2

theorem success_mass (H : History G) :
    weightedEvent (R.experiment C H) (R.success C)=survivingMass C.steps H := by
  exact actual_joint_completion_mass C.steps H (fun h=>(R.plan h).steps (fun _=>none)) R.start
    (fun z _ _=>(R.plan z.1).full_sweep_mass (R.start z.1))

theorem no_extra_reserve_date {k : Nat} {rate : Rat} (rate0 : 0≤rate)
    (A : C.DemandBook k rate) (D : List (Fin J)) (len : D.length=k)
    (ask : Fin j→Option (Fin v)) (p0 : 0≤p) (H : History G) :
    weightedEvent (R.experiment C H) (fun z=>
      passes ((C.datedSteps rate0 A D len).map BoundedStep.guard) z.1 &&
        passes (((R.plan z.1).steps ask).map BoundedStep.guard) z.2)≤
      rate^k*(2*p)^((List.finRange j).countP fun a=>(ask a).isSome) := by
  let S := (List.finRange j).countP fun a=>(ask a).isSome
  unfold experiment jointOutcomes
  have b0 : 0≤(2*p)^S := Rat.pow_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) p0)
  let ord := C.datedSteps rate0 A D len
  let B := fun h : List (History G)=>histories (((R.plan h).steps (fun _=>none)).map BoundedStep.trial) (R.start h)
  have rl (h : List (History G)) : ((R.plan h).steps ask).map BoundedStep.trial=
      ((R.plan h).steps (fun _=>none)).map BoundedStep.trial := by
    rw [(R.plan h).same_trial_steps ask,(R.plan h).same_trial_steps (fun _=>none)]
  have nn (t : History G→List (History G×Rat)) (ht : t∈C.steps.map BoundedStep.trial)
      (z : History G) (a : History G×Rat) (ha : a∈t z) : 0≤a.2 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    exact e.nonnegative z a ha
  have cap (x : List (History G)×Rat) (_ : x∈histories (C.steps.map BoundedStep.trial) H)
      (_ : passes (ord.map BoundedStep.guard) x.1=true) :
      weightedEvent (B x.1) (passes (((R.plan x.1).steps ask).map BoundedStep.guard))≤(2*p)^S := by
    unfold B
    rw [←rl]
    unfold weightedEvent
    rw [charge_history]
    exact (R.plan x.1).requested_mass (R.start x.1) ask
  apply Rat.le_trans (bind_event_capped (histories (C.steps.map BoundedStep.trial) H) B
    (fun x h=>histories_nonnegative _ _ nn x h)
    (passes (ord.map BoundedStep.guard))
    (fun x=>passes (((R.plan x).steps ask).map BoundedStep.guard)) _ cap)
  rw [Rat.mul_comm ((2*p)^S)]
  apply Rat.mul_le_mul_of_nonneg_right _ b0
  rw [←C.dated_same_trial rate0 A D len]
  unfold weightedEvent
  rw [charge_history]
  exact C.dated_mass rate0 A D len H

end ReserveFactory
end BHPT.PathCase
