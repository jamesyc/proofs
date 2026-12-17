module
public import BHPT.PathCaseMultiplicityBackupKernel
public import BHPT.PathCaseMultiplicityUnion

@[expose] public section

/-! Represent the reserve phase with a fixed sweep over the original
atom IDs. Covered jobs are no-ops; uncovered jobs are bought from
the same real legal row. Thus a demanded reserve atom needs no
additional union over an adaptively observed date. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary BHPT.PathCase
variable {v g j : Nat} {S : Fin j→AtomTemplate v g} {M K : Nat} {p q : Rat}

structure NativeReserveSchedule (T : List (AtomChoice S)) (U : List (Fin j))
    (M K : Nat) (p q : Rat) where
  law : ∀ a,NativeBackupLaw T a p q
  M0 : 0<M
  p0 : 0≤p
  q0 : 0≤q
  rank : ∀ a,(S a).free≤K
  fixed : ∀ a∈U,(S a).fixed≤2
  total : U.length≤2*M*M
  guests : ∀ i,count U (fun a => decide ((S a).guest=i))≤M
  anchors : ∀ x,count U (fun a => decide (x∈backupFixed (S := S) a))≤M
  one : (M:Rat)*p≤1/(100*((K:Rat)+1))
  two : (M:Rat)*(M:Rat)*q≤1/(100*((K:Rat)+1))
  degree : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0)

namespace NativeReserveSchedule
variable {T : List (AtomChoice S)} {U : List (Fin j)} (P : NativeReserveSchedule T U M K p q)
variable (a : Fin j) (B : BackupSnapshot T U M)

noncomputable def reserveTrial : List (BackupSnapshot T U M×Rat) := by
  classical
  let B₀ : BackupSnapshot T U M := { B with last := none }
  if ua : a∈U then
    if new : a∈B.done then exact [(B₀,1)] else
      let G := atomChoiceHypergraph T
      let barrier := backupBarrier B.paid.paid a M
      let A := openBackupRow G barrier (P.law a).row
      let w := openBackupWeight G barrier (P.law a).row (P.law a).weight
      let h := standard_native_backup_half_law T M K P.M0 B.paid B.distinct B.allowed
        a ua p q P.p0 P.q0 (P.law a) P.rank P.fixed P.total P.guests P.anchors P.one P.two
        B.fromTable P.degree
      exact B.trial a ua new A h.2.2.1 w
  else exact [(B₀,1)]

theorem reserve_trial_law :
    (∀ z∈P.reserveTrial a B,0≤z.2) ∧ ((P.reserveTrial a B).map Prod.snd).sum=1 ∧
    (∀ y,((P.reserveTrial a B).map fun h=>
      if BackupSnapshot.namedSlot a y h.1 then h.2 else 0).sum≤2*p) := by
  classical
  unfold reserveTrial
  split
  · rename_i ha
    split
    · simp [BackupSnapshot.namedSlot,Rat.add_zero]
      exact ⟨(by decide : (0:Rat)≤1),fun _=>Rat.mul_nonneg (by decide) P.p0⟩
    · rename_i fresh
      have h := standard_native_backup_half_law T M K P.M0 B.paid B.distinct B.allowed
        a ha p q P.p0 P.q0 (P.law a) P.rank P.fixed P.total P.guests P.anchors P.one P.two
        B.fromTable P.degree
      refine ⟨fun z hz=>B.trial_weight_nonneg a ha fresh _ _ _ h.1 z hz,?_,?_⟩
      · rw [BackupSnapshot.trial_weight_total]
        exact h.2.1
      · intro y
        rw [BackupSnapshot.trial_weight_named_slot]
        exact h.2.2.2 y
  · simp [BackupSnapshot.namedSlot,Rat.add_zero]
    exact ⟨(by decide : (0:Rat)≤1),fun _=>Rat.mul_nonneg (by decide) P.p0⟩

noncomputable def stoppedStep (ask : Option (Fin v)) : BoundedStep (BackupSnapshot T U M) where
  trial := P.reserveTrial a
  guard _ z := match ask with
    | none => true
    | some y=>BackupSnapshot.namedSlot a y z
  limit := if ask.isSome then 2*p else 1
  limit0 := by
    cases ask with
    | none => exact (by decide : (0:Rat)≤1)
    | some y => exact Rat.mul_nonneg (by decide : (0:Rat)≤2) P.p0
  nonnegative z b h := (P.reserve_trial_law a z).1 b h
  chance z := by
    cases ask with
    | none =>
      simp only [ite_true,Option.isSome_none,Bool.false_eq_true,ite_false]
      rw [(P.reserve_trial_law a z).2.1]
      exact Rat.le_refl
    | some y => exact (P.reserve_trial_law a z).2.2 y

theorem reserve_trial_paid (z : BackupSnapshot T U M×Rat) (hz : z∈P.reserveTrial a B) :
    B.done⊆z.1.done ∧ (a∈U→a∈z.1.done) := by
  unfold reserveTrial at hz
  split at hz
  · rename_i m
    split at hz
    · rename_i done
      rcases List.mem_singleton.mp hz with rfl
      exact ⟨fun _ h=>h,fun _=>done⟩
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨fun _ h=>List.mem_cons_of_mem _ h,fun _=>List.mem_cons_self ..⟩
  · rename_i no
    rcases List.mem_singleton.mp hz with rfl
    exact ⟨fun _ h=>h,fun h=>False.elim (no h)⟩

noncomputable def steps (ask : Fin j→Option (Fin v)) :
    List (BoundedStep (BackupSnapshot T U M)) :=
  (List.finRange j).map (fun a=>P.stoppedStep a (ask a))

theorem same_trial_steps (ask : Fin j→Option (Fin v)) :
    (P.steps ask).map BoundedStep.trial=(List.finRange j).map P.reserveTrial := by
  rw [steps,List.map_map]
  rfl

theorem full_sweep_mass (B : BackupSnapshot T U M) :
    survivingMass (P.steps (fun _=>none)) B=1 := by
  have lo : (1:Rat)^(P.steps (fun _=>none)).length≤survivingMass (P.steps (fun _=>none)) B := by
    apply surviving_mass_floor _ _ _ (by decide)
    intro t ht z
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    change 1≤((P.reserveTrial a z).map (fun b=>if true then b.2 else 0)).sum
    rw [show (fun b : BackupSnapshot T U M×Rat=>if true then b.2 else 0)=Prod.snd from rfl,
      (P.reserve_trial_law a z).2.1]
    exact Rat.le_refl
  have hi := surviving_mass_capped (P.steps (fun _=>none)) B
  have one : (((P.steps (fun _=>none)).map BoundedStep.limit).prod)=1 := by
    rw [steps,List.map_map]
    let A := List.finRange j
    change (A.map (fun _=>(1:Rat))).prod=1
    clear hi lo
    induction A with
    | nil => rfl
    | cons a A ih => simp [ih]
  rw [one] at hi
  have o (n : Nat) : (1:Rat)^n=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Rat.pow_succ,ih,Rat.mul_one]
  rw [o] at lo
  exact Rat.le_antisymm hi lo

theorem requested_mass (B : BackupSnapshot T U M) (ask : Fin j→Option (Fin v)) :
    survivingMass (P.steps ask) B≤(2*p)^((List.finRange j).countP fun a=>(ask a).isSome) := by
  have h := surviving_mass_capped (P.steps ask) B
  rw [steps,List.map_map] at h
  change _≤((List.finRange j).map (fun a=>if (ask a).isSome then 2*p else 1)).prod at h
  apply Rat.le_trans h
  let A := List.finRange j
  change (A.map (fun a=>if (ask a).isSome then 2*p else 1)).prod≤(2*p)^(A.countP fun a=>(ask a).isSome)
  clear h
  induction A with
  | nil => simp
  | cons a A ih =>
    cases h : (ask a).isSome
    · simpa only [List.countP_cons,h,ite_false,Bool.false_eq_true,Nat.add_zero,List.map_cons,
        List.prod_cons,Rat.one_mul] using ih
    · have e := Rat.mul_le_mul_of_nonneg_left ih (Rat.mul_nonneg (by decide : (0:Rat)≤2) P.p0)
      simp only [List.countP_cons,h,ite_true,List.map_cons,List.prod_cons,Rat.pow_succ]
      rw [Rat.mul_comm ((2*p)^(A.countP fun a=>(ask a).isSome))]
      exact e


end NativeReserveSchedule
end BHPT.AtomPrep
