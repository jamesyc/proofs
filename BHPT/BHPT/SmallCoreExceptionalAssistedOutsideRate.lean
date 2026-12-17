module
public import BHPT.SmallCoreExceptionalSpreadSampleBook
public import BHPT.SmallCorePartnerCharge
public import BHPT.SmallCoreExceptionalWorldCharges
public import BHPT.SmallCoreAssistedLargeContactReplay
public import BHPT.SmallCoreAssistedLargePanelPeak

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner ExceptionalSpread
variable {w : Nat} {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m) {Q C W : List (Fin w)}

private theorem only_outside {H : Graph w}
    (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps))
    (sep : ∀ x∈C,x∉Q) (off : ∀ x∈W,x∉Q++C)
    (f0 : f.image X.main.g₀∈Q) (f1 : f.image X.main.g₁∈Q)
    (centers : ∀ u∈X.main.centers,f.image u∈Q) (donors : ∀ u∈donorSites X.steps,f.image u∈W)
    (u : Fin T.order) (ul : u∈finalLive X.fixed X.steps) (uc : f.image u∈C) :
    u=X.outside := by
  rcases X.main_or_donor u ul with h|h
  · rcases List.mem_append.mp h with t|t
    · change u∈[X.outside,X.main.g₀,X.main.g₁] at t
      rcases List.mem_cons.mp t with rfl|t
      · rfl
      · rcases List.mem_cons.mp t with rfl|t
        · exact False.elim (sep _ uc f0)
        · have eql := List.eq_of_mem_singleton t
          exact False.elim (sep _ uc (eql.symm ▸ f1))
    · exact False.elim (sep _ uc (centers u t))
  · exact False.elim (off _ (donors u h) (List.mem_append_right _ uc))

theorem assisted_outside_occupancy {H : Graph w}
    (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps))
    (sep : ∀ x∈C,x∉Q) (off : ∀ x∈W,x∉Q++C)
    (f0 : f.image X.main.g₀∈Q) (f1 : f.image X.main.g₁∈Q)
    (centers : ∀ u∈X.main.centers,f.image u∈Q) (donors : ∀ u∈donorSites X.steps,f.image u∈W) :
    ((finalLive X.fixed X.steps).map f.image |>.filter (fun y=>decide (y∈C))).length≤1 := by
  let L := (finalLive X.fixed X.steps).filter (fun u=>decide (f.image u∈C))
  have ld : L.Nodup := X.prefix_live_distinct.filter _
  have sub : L⊆[X.outside] := by
    intro u hm
    have z := List.mem_filter.mp hm
    exact List.mem_singleton.mpr (X.only_outside f sep off f0 f1 centers donors u z.1
      (of_decide_eq_true z.2))
  have ml := ld.length_le_of_subset sub
  rw [List.filter_map,List.length_map]
  exact ml

/-- C is the actual assisted address roster contained in U.  Contact
to C must be guarded separately from the older passive Q account. -/
theorem assisted_C_guard (old : List (Edge w))
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) old) (finalLive X.fixed X.steps))
    (sep : ∀ x∈C,x∉Q) (off : ∀ x∈W,x∉Q++C)
    (f0 : f.image X.main.g₀∈Q) (f1 : f.image X.main.g₁∈Q)
    (centers : ∀ u∈X.main.centers,f.image u∈Q) (donors : ∀ u∈donorSites X.steps,f.image u∈W)
    (guard : ∀ u∈finalLive X.fixed X.steps,f.image u∈W→
      f.image u∉busyForest (incidenceRows old C) (m/10000000000))
    (prior : ∀ x∈W,(targetsInto old C x).length≤m/10000000000+1) :
    ∀ x∈W,(targetsInto (old++f.payment (fun _=>true)) C x).length≤m/10000000000+1 :=
  replay_paid_donor_caps old f _ C W _ 1 prior guard
    (X.assisted_outside_occupancy f sep off f0 f1 centers donors)

/-- These are the true core edges incident to the sole original
outside root, with the exact preassigned C label. -/
theorem assisted_C_payment_mass {H : Graph w}
    (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps)) (cn : C.Nodup)
    (sep : ∀ x∈C,x∉Q) (off : ∀ x∈W,x∉Q++C)
    (f0 : f.image X.main.g₀∈Q) (f1 : f.image X.main.g₁∈Q)
    (centers : ∀ u∈X.main.centers,f.image u∈Q) (donors : ∀ u∈donorSites X.steps,f.image u∈W) :
    n*mass (f.payment (fun _=>true)) (qCost C)≤100*b*p := by
  let A := f.payment (fun _=>true)
  rw [cost_eq_target_total A C cn]
  have each (x : Fin w) (xc : x∈C) :
      (debitTargets A x).length≤if x=f.image X.outside then T.coreGraph.degree X.outside else 0 := by
    split
    · rename_i matchAddr
      rw [matchAddr]
      exact Nat.le_trans (f.payment_debit_charge (fun _=>true)
        (X.core_bundle_live _ List.mem_cons_self) rfl) (X.prefix_degree_le X.outside)
    · rename_i no
      have z := X.foreign_outside_untouched f (f.image X.outside) x rfl no xc sep off f0 f1 centers donors
      change debitTargets A x=[] at z
      simp [z]
  have sum := DegreeLedger.sum_map_le C _ _ each
  change mass C _≤mass C _ at sum
  have bound : mass C (fun x=>if x=f.image X.outside then T.coreGraph.degree X.outside else 0)≤
      T.coreGraph.degree X.outside := by
    have s := bill_single_cap C id (fun _ => T.coreGraph.degree X.outside)
      (by simpa only [List.map_id] using cn) _ (fun _ _ =>Nat.le_refl _) (f.image X.outside)
    simpa only [forestLoad,mass,List.map_map,Function.comp_def,id_eq] using s
  have cost := Nat.mul_le_mul_left n (Nat.le_trans sum bound)
  have ro := U.bounds _ (X.source List.mem_cons_self)
  exact Nat.le_trans cost (Nat.le_trans ro.2.2
    (Nat.mul_le_mul_left _ (Nat.le_of_lt X.outsideStock.2)))

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

/-- At most one hundredth of the donor palette is lost to the
assisted outside-contact meter, with integer rounding paid. -/
theorem assisted_C_busy_size {w n b m p t : Nat} (D : List (Edge w)) (C W : List (Fin w))
    (n0 : 0<n) (scale : 10^20*b≤n) (mBig : 10^12≤m) (wide : m≤W.length)
    (few : t≤m) (pSmall : p≤8*m)
    (bill : n*mass D (qCost C)≤100*b*p*t) :
    (busyForest (incidenceRows D C) (m/10000000000)).length≤W.length/100 := by
  let d := (busyForest (incidenceRows D C) (m/10000000000)).length
  let a := m/10000000000
  let z := W.length/100
  have a0 : 0<a := by dsimp [a];omega
  have mA : m≤20000000000*a := by dsimp [a];omega
  have wA : W.length≤200*z := by dsimp [z];omega
  have span := Nat.mul_le_mul mA wA
  have span' : m*W.length≤4000000000000*(a*z) := by
    rw [show (4000000000000:Nat)=20000000000*200 by decide]
    exact Nat.le_trans span (Nat.le_of_eq (by ac_rfl))
  have first := Nat.mul_le_mul pSmall (Nat.le_trans few wide)
  have thin : 4000000000000*(100*b*p*t)≤n*(m*W.length) := by
    calc
      4000000000000*(100*b*p*t) = (400000000000000*b)*(p*t) := by
        rw [show (400000000000000:Nat)=4000000000000*100 by decide]; ac_rfl
      _ ≤ (400000000000000*b)*(8*m*W.length) := Nat.mul_le_mul_left _ first
      _ = (3200000000000000*b)*(m*W.length) := by
        rw [show (3200000000000000:Nat)=400000000000000*8 by decide]; ac_rfl
      _ ≤ n*(m*W.length) := Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.mul_le_mul_right b (by decide : (3200000000000000:Nat)≤10^20)) scale)
  have lower := donor_busy_true D C a
  change a*d≤mass D (qCost C) at lower
  have path : 4000000000000*(n*(a*d))≤n*(4000000000000*(a*z)) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left n lower) bill))
      (Nat.le_trans thin (Nat.mul_le_mul_left _ span'))
  have compare : (4000000000000*n*a)*d≤(4000000000000*n*a)*z := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using path
  exact Nat.le_of_mul_le_mul_left compare (Nat.mul_pos (Nat.mul_pos (by decide) n0) a0)

end BHPT.SmallCore.ExceptionalSelected
