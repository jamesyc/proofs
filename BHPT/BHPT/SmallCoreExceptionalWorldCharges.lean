module
public import BHPT.SmallCoreRegularFringeReplay
public import BHPT.SmallCoreAssistedDonorStock
public import BHPT.SmallCoreAssistedClosedCharge
public import BHPT.SmallCoreAssistedCharge
public import BHPT.SmallCoreAssistedDebitUpdate

@[expose] public section

namespace BHPT.SmallCore.Assisted

theorem singleton_debit_targets (e : Edge w) (x : Fin w) :
    (debitTargets [e] x).length=(if x=e.low then 1 else 0)+(if x=e.high then 1 else 0) := by
  by_cases a : x=e.low <;> by_cases b : x=e.high
  · exact False.elim (e.low_ne_high (a.symm.trans b))
  · simp [debitTargets,a,e.low_ne_high]
  · simp [debitTargets,b,Ne.symm e.low_ne_high]
  · simp [debitTargets,a,b]

private theorem point_mass {W : List (Fin w)} (nd : W.Nodup) (x : Fin w) :
    mass W (fun y => if y=x then 1 else 0)=(if x∈W then 1 else 0) := by
  induction W with
  | nil => simp [mass]
  | cons a R ih =>
    have hh := List.nodup_cons.mp nd
    change (if a=x then 1 else 0)+mass R (fun y => if y=x then 1 else 0)=_
    rw [ih hh.2]
    by_cases eq : a=x
    · subst a
      simp [hh.1]
    · simp [eq,Ne.symm eq]

/-- Sum of exact opposite-endpoint charges on a finite donor list.
This is a double count of the actual world edges, not an occupancy
assumption or an upper count of all edges elsewhere. -/
theorem cost_eq_target_total (E : List (Edge w)) (W : List (Fin w)) (nd : W.Nodup) :
    mass E (qCost W)=mass W (fun x => (debitTargets E x).length) := by
  induction E with
  | nil =>
    change 0=mass W (fun _ => 0)
    rw [mass_const,Nat.zero_mul]
  | cons e L ih =>
    change qCost W e+mass L (qCost W)=mass W (fun x => (debitTargets ([e]++L) x).length)
    have row (x : Fin w) :
        (debitTargets ([e]++L) x).length=(if x=e.low then 1 else 0)+(if x=e.high then 1 else 0)+
          (debitTargets L x).length := by rw [debit_targets_add,List.length_append,singleton_debit_targets]
    have r : mass W (fun x => (debitTargets ([e]++L) x).length)=
        (mass W (fun x => if x=e.low then 1 else 0)+mass W (fun x => if x=e.high then 1 else 0))+
          mass W (fun x => (debitTargets L x).length) := by
      clear ih nd
      induction W with
      | nil => rfl
      | cons x W sub =>
        change (debitTargets ([e]++L) x).length + mass W _ = _
        rw [row x,sub]
        simp only [mass,List.map_cons,List.sum_cons]
        omega
    rw [r,point_mass nd,point_mass nd,←ih]

end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem internal_rest_bound (x : Fin (m+1+p)) :
    (debitTargets Z.internalDebits x).length≤width n R := by
  have nd := debit_targets_nodup Z.internal_debits_nodup x
  have sub : debitTargets Z.internalDebits x⊆Z.internalPeers x := by
    intro y ym
    obtain ⟨e,found,eq⟩ := List.mem_map.mp ym
    obtain ⟨em,hit⟩ := List.mem_filter.mp found
    have order : x=e.low ∨ x=e.high := of_decide_eq_true hit
    exact Z.internal_peer (List.mem_map.mpr ⟨e,em,by
      rw [←eq,←Leaf.name_ofDistinct (other_ne x e order),other_recovers x e order]⟩)
  exact Nat.le_trans (nd.length_le_of_subset sub) (Z.internal_peers_length x)

theorem internal_rest_total :
    mass Z.internalDebits (qCost Z.restLabels)≤Z.restLabels.length*width n R := by
  have nd := (List.nodup_append.mp Z.exception_separate).2.1
  rw [cost_eq_target_total _ _ nd]
  have h := DegreeLedger.sum_map_le Z.restLabels (fun x => (debitTargets Z.internalDebits x).length)
    (fun _ => width n R) (fun x _ => Z.internal_rest_bound x)
  change _≤mass Z.restLabels (fun _ => width n R) at h
  rwa [mass_const,Nat.mul_comm] at h

end BHPT.SmallCore.Regular.Layout
