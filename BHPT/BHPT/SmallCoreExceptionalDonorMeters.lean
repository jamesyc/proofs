module
public import BHPT.SmallCoreExceptionalPhysicalCells

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted
variable {w : Nat}

/-- Three ledgers on the same donor; incidences include preassigned
auxiliaries, whereas the child ledgers charge original rooted lists. -/
structure DonorMeters (w : Nat) where
  incidences : List (Fin w×Nat)
  selectedChildren : List (Fin w×Nat)
  spreadChildren : List (Fin w×Nat)

namespace DonorMeters

def ban (B : DonorMeters w) (m p : Nat) : List (Fin w) :=
  busyForest B.incidences (m/100000) ++ busyForest B.selectedChildren (1000000*m) ++
    (if p=0 then [] else busyForest B.spreadChildren (1000*p))

def pay (B : DonorMeters w) (y : Fin w) (i s a : Nat) : DonorMeters w :=
  ⟨(y,i)::B.incidences,(y,s)::B.selectedChildren,(y,a)::B.spreadChildren⟩

structure Caps (B : DonorMeters w) (m p : Nat) : Prop where
  degree : ∀ y,forestLoad B.incidences y≤m/100000+m/10000000000
  selected : ∀ y,forestLoad B.selectedChildren y≤1000000*m+10009*m
  spread : ∀ y,forestLoad B.spreadChildren y≤1000*p+101*p

theorem pay_safe (B : DonorMeters w) (m p : Nat) (y : Fin w) (i s a : Nat)
    (C : B.Caps m p) (off : y∉B.ban m p)
    (iCap : i≤m/10000000000) (sCap : s≤10009*m) (aCap : a≤101*p) :
    (B.pay y i s a).Caps m p := by
  have med : y∉busyForest B.incidences (m/100000) :=
    fun h => off (List.mem_append_left _ (List.mem_append_left _ h))
  have sel : y∉busyForest B.selectedChildren (1000000*m) :=
    fun h => off (List.mem_append_left _ (List.mem_append_right _ h))
  refine ⟨forestLoad_insert _ _ _ _ _ C.degree med iCap,
    forestLoad_insert _ _ _ _ _ C.selected sel sCap,?_⟩
  by_cases h : p=0
  · subst p
    have z : a=0 := by omega
    subst a
    intro x
    have l := C.spread x
    change (if y=x then 0 else 0)+forestLoad B.spreadChildren x≤_
    simpa using l
  · have aux : y∉busyForest B.spreadChildren (1000*p) := fun j =>
      off (List.mem_append_right _ (by simpa [h] using j))
    exact forestLoad_insert _ _ _ _ _ C.spread aux aCap

theorem donor_stop_bounds {B : DonorMeters w} {m p : Nat} (C : B.Caps m p) :
    (∀ y,10000*forestLoad B.incidences y≤m) ∧
    (∀ y,forestLoad B.selectedChildren y≤2000000*m) ∧
    (∀ y,forestLoad B.spreadChildren y≤1200*p) := by
  exact ⟨fun y => by have h := C.degree y; omega,
    fun y => by have h := C.selected y; omega,
    fun y => by have h := C.spread y; omega⟩

theorem donor_masks_size (B : DonorMeters w) (m p d : Nat)
    (big : 1000000≤m) (dSmall : d≤m)
    (inc : 10000000000*mass B.incidences Prod.snd≤m*m)
    (selected : mass B.selectedChildren Prod.snd≤10009*m*m)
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
  have v' : 1000000*v≤10009*m := by
    have n := Nat.le_trans (busyForest_count B.selectedChildren (1000000*m)) selected
    change (1000000*m)*v≤10009*m*m at n
    apply (Nat.mul_le_mul_left_iff mp).mp
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using n
  unfold ban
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

private theorem sum_sub {L K : List Nat} (h : L.Sublist K) : L.sum≤K.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (Nat.le_add_left _ a)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih a

/-- Charge the actual owner label first, then sum the disclosed bill
at each actual donor adjacent to the blocked head. -/
theorem subbill_donor_losses (B : DonorMeters w) {m p : Nat} (C : B.Caps m p)
    (D : List (Edge w)) (nd : D.Nodup) (W : List (Fin w)) (x : Fin w)
    (lost : List (Fin w×Nat)) (le : lost.Sublist B.selectedChildren)
    (fromOld : ∀ a∈lost,a.1∈targetsInto D W x) :
    mass lost Prod.snd≤(targetsInto D W x).length*(2000000*m) := by
  let N := targetsInto D W x
  have nN : N.Nodup := (debit_targets_nodup nd x).filter _
  have filter : lost.filter (fun a=>decide (a.1∈N))=lost :=
    List.filter_eq_self.mpr (fun a h => decide_eq_true (fromOld a h))
  have ident := mass_weighted_bucket N nN lost Prod.fst Prod.snd
  rw [filter] at ident
  rw [←ident]
  have each (y : Fin w) : mass (bucket lost Prod.fst y) Prod.snd≤forestLoad B.selectedChildren y := by
    unfold bucket forestLoad
    rw [show mass (lost.filter (fun a=>decide (a.1=y))) Prod.snd=
      mass lost (fun a=>if a.1=y then a.2 else 0) by
        simpa only [mass,decide_eq_true_eq] using (DegreeLedger.sum_filter_as_weight lost (fun a=>decide (a.1=y)) Prod.snd)]
    exact sum_sub (le.map _)
  have p := DegreeLedger.sum_map_le N _ (fun _ => 2000000*m)
    (fun y _ => Nat.le_trans (each y) ((donor_stop_bounds C).2.1 y))
  change _≤mass N (fun _ => 2000000*m) at p
  rwa [mass_const,Nat.mul_comm (2000000*m) N.length] at p

end DonorMeters
end BHPT.SmallCore.ExceptionalSelected
