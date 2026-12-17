module
public import BHPT.SmallCoreAssistedLargeMeasuredRoom
public import BHPT.SmallCoreAssistedLargeContactReplay

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- The total incidences to any donor pool are bounded by twice the
length of the literal physical list. Each edge has only two addresses. -/
theorem all_contact_mass (E : List (Edge w)) (W : List (Fin w)) :
    mass E (qCost W)≤2*E.length := by
  have h := DegreeLedger.sum_map_le E (qCost W) (fun _ => 2) (fun e _ => by
    by_cases a : e.low∈W <;> by_cases c : e.high∈W <;> simp [qCost,a,c])
  change mass E (qCost W)≤mass E (fun _ => 2) at h
  rwa [mass_const] at h

theorem actual_busy_count (E : List (Edge w)) (W : List (Fin w))
    (threshold B : Nat) (pos : 0<threshold) (sparse : 2*E.length≤threshold*B) :
    (busyForest (incidenceRows E W) threshold).length≤B :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans (donor_busy_true E W threshold)
    (Nat.le_trans (all_contact_mass E W) sparse)) pos

/-- An arbitrary additional native donor filter may be composed with the
dated Q-contact ban, provided its actual extra slots were reserved in the
blueprint. No fixed image/insertion is altered. -/
theorem Room.extra_donor_ban {Q W qBan first extra : List (Fin w)}
    {floor oc core fixed cLoss dLoss fLoss : Nat}
    (A : Room Q W qBan first floor oc core fixed cLoss dLoss fLoss)
    (size : 1+first.length+extra.length+core+fixed+dLoss+fixed*fLoss≤W.length) :
    Room Q W qBan (first++extra) floor oc core fixed cLoss dLoss fLoss := by
  refine ⟨A.cRoom,?_,A.disjoint,A.qNodup,A.wNodup⟩
  rw [List.length_append]
  omega

end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m)

theorem double_donor_cap {Q C W : List (Fin w)} (old : List (Edge w))
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) old) (finalLive X.fixed X.steps))
    (outside : f.image X.outside∈C) (ap : ∀ y∈C,y∉Q)
    (g₀ : f.image X.main.g₀∈Q) (g₁ : f.image X.main.g₁∈Q)
    (hq : ∀ u∈X.main.centers,f.image u∈Q)
    (threshold : Nat)
    (donor : ∀ u∈donorSites X.steps,f.image u∈W ∧
      f.image u∉contactBan old Q p++busyForest (incidenceRows old W) threshold)
    (apart : ∀ x∈W,x∉Q++C)
    (panel : ∀ x∈W,(targetsInto old Q x).length≤2*(p/1000000))
    (wCap : ∀ x∈W,(targetsInto old W x).length≤threshold+b)
    (small : T.coreLabels.length≤b) (bigK : 3000000000000≤K) :
    (∀ x∈W,(targetsInto (old++f.payment (fun _ => true)) Q x).length≤2*(p/1000000)) ∧
    (∀ x∈W,(targetsInto (old++f.payment (fun _ => true)) W x).length≤threshold+b) := by
  refine ⟨X.debit_donor_panel old f outside ap g₀ g₁ hq
    (fun u um => ⟨(donor u um).1,fun h => (donor u um).2 (List.mem_append_left _ h)⟩)
    apart panel bigK,?_⟩
  have safe (u : Fin T.order) (um : u∈finalLive X.fixed X.steps)
      (here : f.image u∈W) : f.image u∉busyForest (incidenceRows old W) threshold := by
    rcases X.main_or_donor u um with front|tail
    · rcases List.mem_append.mp front with fixed|centers
      · change u∈[X.outside,X.main.g₀,X.main.g₁] at fixed
        rcases List.mem_cons.mp fixed with rfl|fixed
        · exact False.elim (apart _ here (List.mem_append_right _ outside))
        · rcases List.mem_cons.mp fixed with rfl|fixed
          · exact False.elim (apart _ here (List.mem_append_left _ g₀))
          · exact False.elim (apart _ here
              (List.mem_append_left _ ((List.eq_of_mem_singleton fixed).symm ▸ g₁)))
      · exact False.elim (apart _ here (List.mem_append_left _ (hq _ centers)))
    · exact fun h => (donor u tail).2 (List.mem_append_right _ h)
  have core := Nat.le_trans
    (X.prefix_live_distinct.length_le_of_subset (fun u h => X.prefix_live_core u h)) small
  have count : ((finalLive X.fixed X.steps).map f.image |>.filter (fun y => decide (y∈W))).length≤b :=
    Nat.le_trans (List.length_filter_le _ _) (by simpa only [List.length_map] using core)
  exact replay_paid_donor_caps old f (fun _ => true) W W threshold b wCap safe count

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
