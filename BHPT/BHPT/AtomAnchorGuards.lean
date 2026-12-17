module
public import BHPT.AtomSkeletonBudget
public import BHPT.AtomAnchorCalibration

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

def labelMultiplicity (L : List (Fin v)) (z : Fin v) : Nat :=
  L.countP (fun y => decide (y=z))

theorem label_mult_sum (L : List (Fin v)) :
    ((List.finRange v).map (labelMultiplicity L)).sum=L.length := by
  induction L with
  | nil =>
    change ((List.finRange v).map (fun _ => 0)).sum=0
    rw [DegreeLedger.sum_map_const,Nat.zero_mul]
  | cons x L ih =>
    have f (z : Fin v) (_ : z∈List.finRange v) :
        labelMultiplicity (x::L) z=labelMultiplicity L z+(if decide (x=z) then 1 else 0) := by
      unfold labelMultiplicity
      by_cases e : x=z <;> simp [e]
    rw [List.map_congr_left f,Graph.sum_map_add,ih,
      sum_if_const_nat,List.countP_eq_length_filter,Nat.mul_one]
    have eq : ((List.finRange v).filter fun y => decide (x=y)).Perm [x] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
        (fun y => by simp [eq_comm])
    rw [eq.length_eq]
    rfl

def saturatedLabels (L : List (Fin v)) (T : Nat) : List (Fin v) :=
  (List.finRange v).filter (fun y => decide (T≤labelMultiplicity L y))

theorem saturated_labels_paid (L : List (Fin v)) (T : Nat) :
    (saturatedLabels L T).length*T≤L.length := by
  have a := DegreeLedger.sum_map_le (List.finRange v)
    (fun y => if decide (T≤labelMultiplicity L y) then T else 0)
    (labelMultiplicity L) (fun y _ => by
      cases e : decide (T≤labelMultiplicity L y)
      · simpa only [e,Bool.false_eq_true,ite_false] using Nat.zero_le (labelMultiplicity L y)
      · simpa only [e,ite_true] using of_decide_eq_true e)
  rw [sum_if_const_nat,List.countP_eq_length_filter,label_mult_sum] at a
  exact a

theorem saturated_labels_bound (L : List (Fin v)) (T B : Nat) (T0 : 0<T)
    (stock : L.length≤B*T) : (saturatedLabels L T).length≤B :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (saturated_labels_paid L T) stock) T0

theorem not_saturated_label {L : List (Fin v)} {T : Nat} {y : Fin v} (ok : y∉saturatedLabels L T) :
    labelMultiplicity L y<T := by
  by_cases pos : T≤labelMultiplicity L y
  · exact False.elim (ok (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true pos⟩))
  · exact Nat.lt_of_not_ge pos

/-- Raw availability already rules out used *old* guest slots
and paid *old* direct edges via zero tag weights; these large
sets are deliberately not charged to the new-stage exclusions. -/
structure AnchorGuardStock (v g : Nat) where
  fixedHubs : List (HubPlacement v g)
  radius : Nat
  newSlots : Fin g→List (Fin v)
  liveDirect : List (Edge v)
  allLinks : List (Edge v)
  charges : List (Fin v)
  pairCap : Nat
  hostCap : Nat

def AnchorGuardStock.targets (S : AnchorGuardStock v g) (i : Fin g)
    (near earlier direct : List (Fin v)) : List (Fin v) :=
  S.newSlots i ++ nearHosts S.fixedHubs S.radius (.inr i) ++
    near.flatMap (fun y => nearHosts S.fixedHubs S.radius (.inl y)) ++
    earlier.flatMap (fun y => saturatedLabels (oldNeighbors S.allLinks y) S.pairCap) ++
    direct.flatMap (oldNeighbors S.liveDirect) ++ saturatedLabels S.charges S.hostCap

def AnchorGuardStock.allowed (S : AnchorGuardStock v g) (i : Fin g)
    (near earlier direct : List (Fin v)) (y : Fin v) : Bool :=
  decide (y∉S.targets i near earlier direct)

theorem AnchorGuardStock.rejected (S : AnchorGuardStock v g) (i : Fin g)
    (near earlier direct : List (Fin v)) :
    anchorReject (S.allowed i near earlier direct)≤(S.targets i near earlier direct).length := by
  unfold anchorReject
  have incl : (List.finRange v).filter (fun y => !(S.allowed i near earlier direct y)) ⊆
      S.targets i near earlier direct := by
    intro y m
    have e := (List.mem_filter.mp m).2
    simpa only [AnchorGuardStock.allowed,Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] using e
  exact List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) incl

theorem AnchorGuardStock.target_count (S : AnchorGuardStock v g) (i : Fin g)
    (near earlier direct : List (Fin v)) (D pairB dirB hostB : Nat)
    (degree : ∀ x,(rosterIncidence S.fixedHubs x).length≤D) (p0 : 0<S.pairCap) (h0 : 0<S.hostCap)
    (lp : ∀ x∈earlier,(oldNeighbors S.allLinks x).length≤pairB*S.pairCap)
    (ld : ∀ x∈direct,(oldNeighbors S.liveDirect x).length≤dirB)
    (hc : S.charges.length≤hostB*S.hostCap) :
    (S.targets i near earlier direct).length≤(S.newSlots i).length+
      (near.length+1)*(D+1)^S.radius+earlier.length*pairB+direct.length*dirB+hostB := by
  let N := (D+1)^S.radius
  have g := near_hosts_cap S.fixedHubs S.radius D (.inr i) degree
  have ne := flatMap_length_bound near (fun y => nearHosts S.fixedHubs S.radius (.inl y)) N
    (fun y _ => near_hosts_cap S.fixedHubs S.radius D (.inl y) degree)
  have li := flatMap_length_bound earlier (fun y => saturatedLabels (oldNeighbors S.allLinks y) S.pairCap) pairB
    (fun y hy => saturated_labels_bound _ _ _ p0 (lp y hy))
  have d := flatMap_length_bound direct (oldNeighbors S.liveDirect) dirB ld
  have h := saturated_labels_bound S.charges S.hostCap hostB h0 hc
  unfold AnchorGuardStock.targets
  simp only [List.length_append]
  change _≤(S.newSlots i).length+(near.length+1)*N+earlier.length*pairB+direct.length*dirB+hostB
  change _≤N at g
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem AnchorGuardStock.rules {S : AnchorGuardStock v g} {i : Fin g}
    {near earlier direct : List (Fin v)} {y : Fin v} (safe : S.allowed i near earlier direct y=true) :
    y∉S.newSlots i ∧
    (¬Within (hubIncidence (rosterHome S.fixedHubs)) S.radius (.inr i) (.inl y)) ∧
    (∀ x∈near,¬Within (hubIncidence (rosterHome S.fixedHubs)) S.radius (.inl x) (.inl y)) ∧
    (∀ x∈earlier,labelMultiplicity (oldNeighbors S.allLinks x) y<S.pairCap) ∧
    (∀ x∈direct,y∉oldNeighbors S.liveDirect x) ∧
    labelMultiplicity S.charges y<S.hostCap := by
  have h := of_decide_eq_true safe
  have ban : ¬(y∈S.newSlots i ∨ y∈nearHosts S.fixedHubs S.radius (.inr i) ∨
      y∈near.flatMap (fun x => nearHosts S.fixedHubs S.radius (.inl x)) ∨
      y∈earlier.flatMap (fun x => saturatedLabels (oldNeighbors S.allLinks x) S.pairCap) ∨
      y∈direct.flatMap (oldNeighbors S.liveDirect) ∨
      y∈saturatedLabels S.charges S.hostCap) := by
    simpa only [AnchorGuardStock.targets,List.mem_append,or_assoc] using h
  refine ⟨fun m => ban (.inl m),fun m => ban (.inr (.inl (near_hosts_mem S.fixedHubs S.radius _ y m))),
    ?_,?_,?_,not_saturated_label (fun m => ban (.inr (.inr (.inr (.inr (.inr m))))) )⟩
  · exact fun x hx m => ban (.inr (.inr (.inl (List.mem_flatMap.mpr
      ⟨x,hx,near_hosts_mem S.fixedHubs S.radius _ y m⟩))))
  · exact fun x hx => not_saturated_label (fun m => ban (.inr (.inr (.inr
      (.inl (List.mem_flatMap.mpr ⟨x,hx,m⟩))))))
  · exact fun x hx m => ban (.inr (.inr (.inr (.inr (.inl
      (List.mem_flatMap.mpr ⟨x,hx,m⟩))))))

end BHPT.AtomPrep.PinMerge
