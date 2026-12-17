module
public import BHPT.SmallCoreAssistedOutsideReplay
public import BHPT.SmallCoreAssistedBusyBudgets

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner
variable {T : Tree} {n b K q p m w : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m)

abbrev weightedBan (bill : List (Fin w×Nat)) (p : Nat) :=
  busyForest bill (10^10*p)

abbrev contactBan (E : List (Edge w)) (Q : List (Fin w)) (p : Nat) :=
  busyForest (incidenceRows E Q) (p/1000000)

theorem prefix_count (small : T.coreLabels.length≤b) : X.steps.length≤b := by
  apply Nat.le_trans _ small
  change (X.prefixOrder.map _).length≤_
  rw [List.length_map,prefixOrder,(orderedForest_perm T X.main.root X.sourcePrefix).length_eq]
  exact List.length_filter_le _ _

theorem occupancy_cap (bigK : 3000000000000≤K) :
    X.main.centers.length+X.fixed.length≤p/1000000+3 := by
  have g := core_count_tiny p K _ bigK X.main.count
  simp only [List.length_cons] at g
  change _+3≤_
  omega

/-- Construct the cast-free actual Room predicate from dated guard stock,
measured physical contact totals, and the first-order original weight
bill. In particular neither the eligible sets nor tested centers are
supplied by the caller. The third fixed address is debited in donor room. -/
theorem room_from_measured {Q C W : List (Fin w)}
    {pending : List (Fin w×Fin w)} {done : List (Fin w)}
    (L : OutsideReplay Q C p pending done) (E : List (Edge w)) (bill : List (Fin w×Nat))
    (qN : Q.Nodup) (wN : W.Nodup) (qLen : Q.length=p) (apart : ∀ z∈W,z∉Q)
    (d dLoss fLoss : Nat) (dt : done.length+pending.length≤d)
    (groups : 9*d≤p) (big : 2000000≤p) (bigK : 3000000000000≤K)
    (small : T.coreLabels.length≤b)
    (booked : mass bill Prod.snd≤3000000*p*d)
    (charged : 2000000000*mass E (qCost Q)≤p*p)
    (wroom : 1+p/1000+b+3+dLoss+3*fLoss≤W.length) :
    Room Q W ((pairHeads pending++busyForest (tailBills L.arcs) (p/3))++weightedBan bill p)
      (contactBan E Q p) ((65*p+99)/100)
      X.main.centers.length X.steps.length X.fixed.length (2*(p/1000000)) dLoss fLoss := by
  have prior : 9*done.length≤p := by omega
  have guard := guards_reserved_budget pending (Nat.add_comm _ _ ▸ dt) L.guard (by omega) prior
  change (pairHeads pending++busyForest (tailBills L.arcs) (p/3)).length≤3*d at guard
  have weight := weight_busy bill p d (by omega) groups booked
  have wcap : (weightedBan bill p).length≤p/1000 := by
    change 1000*(weightedBan bill p).length≤p at weight
    omega
  have res : ((pairHeads pending++busyForest (tailBills L.arcs) (p/3))++weightedBan bill p).length
      ≤3*d+p/1000 := by rw [List.length_append]; omega
  have wp := donor_busy_true E Q (p/1000000)
  change (p/1000000)*(contactBan E Q p).length≤mass E (qCost Q) at wp
  have wc := Nat.le_trans (Nat.mul_le_mul_left 2000000000 wp) charged
  have key : 2000000000*((p/1000000)*(contactBan E Q p).length)=
      (2000000*(p/1000000))*(1000*(contactBan E Q p).length) := by
    rw [Nat.mul_assoc,←Nat.mul_assoc 2000000 (p/1000000),
      Nat.mul_assoc 2000000 (p/1000000)]
    conv => lhs; rw [show (2000000000 : Nat)=1000*2000000 by decide]
    ac_rfl
  rw [key] at wc
  have pcap : p≤2000000*(p/1000000) := by omega
  have z := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ pcap) wc)
    (show 0<p by omega)
  have scope := actual_65_room p d _ _ _ big groups res (X.occupancy_cap bigK) (Nat.le_refl _)
  refine ⟨?_,?_,apart,qN,wN⟩
  · rw [qLen]
    omega
  · have s := X.prefix_count small
    change 1+(contactBan E Q p).length+X.steps.length+3+dLoss+3*fLoss≤W.length
    omega

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
