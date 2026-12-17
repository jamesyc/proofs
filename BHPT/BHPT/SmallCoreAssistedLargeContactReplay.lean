module
public import BHPT.SmallCoreAssistedLargeCharge
public import BHPT.SmallCoreAssistedLargeMeasuredRoom

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
    (X : LargeAssistedSource U p m) {Q C W : List (Fin w)}

theorem panel_occupancy {A : Graph w}
    (f : PartialEmbedding T.graph A (finalLive X.fixed X.steps))
    (outside : f.image X.outside∉Q)
    (g₀ : f.image X.main.g₀∈Q) (g₁ : f.image X.main.g₁∈Q)
    (hq : ∀ u∈X.main.centers,f.image u∈Q) (hw : ∀ u∈donorSites X.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) :
    ((finalLive X.fixed X.steps).map f.image |>.filter (fun z => decide (z∈Q))).length
      = (X.main.g₀::X.main.g₁::X.main.centers).length := by
  rw [List.filter_map,List.length_map]
  exact (X.source_on_panel f outside g₀ g₁ hq hw apart).length_eq

/-- The past physical lists satisfy the new donor-neighbor cap after
this exact core payment. Unused donor labels carry no new incident
edges; every used donor had passed the dated, literal contact filter. -/
theorem debit_donor_panel (old : List (Edge w))
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) old) (finalLive X.fixed X.steps))
    (outside : f.image X.outside∈C)
    (apartC : ∀ x∈C,x∉Q)
    (g₀ : f.image X.main.g₀∈Q) (g₁ : f.image X.main.g₁∈Q)
    (hq : ∀ u∈X.main.centers,f.image u∈Q)
    (hw : ∀ u∈donorSites X.steps,f.image u∈W ∧ f.image u∉contactBan old Q p)
    (apart : ∀ x∈W,x∉Q++C)
    (bound : ∀ x∈W,(targetsInto old Q x).length≤2*(p/1000000))
    (bigK : 3000000000000≤K) :
    ∀ x∈W,(targetsInto (old++f.payment (fun _ => true)) Q x).length≤2*(p/1000000) := by
  have split (z : Fin w) (h : z∈W) : z∉Q := fun zq => apart z h (List.mem_append_left _ zq)
  have safe (u : Fin T.order) (um : u∈finalLive X.fixed X.steps)
      (here : f.image u∈W) : f.image u∉contactBan old Q p := by
    rcases X.main_or_donor u um with main|donor
    · rcases List.mem_append.mp main with fixed|centers
      · change u∈[X.outside,X.main.g₀,X.main.g₁] at fixed
        rcases List.mem_cons.mp fixed with rfl|next
        · exact False.elim (apart _ here (List.mem_append_right _ outside))
        · rcases List.mem_cons.mp next with rfl|last
          · exact False.elim (split _ here g₀)
          · exact False.elim (split _ here ((List.eq_of_mem_singleton last).symm ▸ g₁))
      · exact False.elim (split _ here (hq _ centers))
    · exact (hw u donor).2
  have fit := X.panel_occupancy f (apartC _ outside) g₀ g₁ hq (fun u hu => (hw u hu).1) split
  have payBound := core_count_tiny p K _ bigK X.main.count
  have len : ((finalLive X.fixed X.steps).map f.image |>.filter (fun z => decide (z∈Q))).length≤p/1000000 := by
    rw [fit]
    omega
  intro x hx
  have a := replay_paid_donor_caps old f (fun _ => true) Q W (p/1000000) (p/1000000)
      (fun y hy => by simpa only [Nat.two_mul] using bound y hy) safe len x hx
  simpa only [Nat.two_mul] using a

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
