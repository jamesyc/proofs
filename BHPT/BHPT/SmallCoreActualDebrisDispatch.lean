module
public import BHPT.SmallCoreSmallDebris
public import BHPT.SmallCoreActualDispatchNumerics

@[expose] public section

namespace BHPT.SmallCore.Regular
open Layout Assisted DiffuseOwner.SampleSchedule.Plan

namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- The only remaining placement branch from this original layout:
a nonempty final exceptional roster too large for the purely guarded
small-remainder construction. The exact incoming maximal peel and
the original old edges are part of this case, not chosen afresh. -/
def LargeDebris (r : RosterSource F G) (d k : Nat) : Prop :=
  ∀ {C : List (Fin (m+1+p))} {S₀ E : List (Edge (m+1+p))},
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀) →
    S.Largest → Z.EarlyRun Z.hostGraph Z.internalDebits E → E.Perm S₀ →
    (∀ e∈Z.internalDebits++E,¬onPanel (C++Z.exceptionPassive) e) →
    C≠[] → p<8*C.length → Nonempty (Z.DebrisLedger r d k)

theorem debris_cases (r : RosterSource F G) {d k τ : Nat}
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat))
    (τpos : 0<τ) (room : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (leafBudget : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100))
    (capSite : τ+k/2≤k) (capDonor : DonorLoad n d (τ+k/2))
    (smallPanel : ∀ (C : List (Fin (m+1+p))),C.Nodup→C⊆Z.exceptionActive→(10^10+1)*Z.panelOrder C≤k)
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k)
    (later : Z.LargeDebris r d k) : Nonempty (Z.DebrisLedger r d k) := by
  obtain ⟨C,S₀,E,S,maximal,⟨run⟩,prior,clear⟩ := Z.native_peel_input_largest
  by_cases empty : C=[]
  · subst C
    have scales := Z.exceptional_profile sc ok (fun _ h => h)
    exact Z.peeled_debris r S maximal run prior τpos sc.wpos sc.packed.bounds.1 room leafBudget capSite
      capDonor (fun x h => ⟨(scales x h).1,sizes x h,(scales x h).2.2⟩)
  by_cases small : 8*C.length≤p
  · have nd := ((List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1).sublist S.remain_sublist_native
    exact Z.small_debris r S maximal run prior small empty sc ok thin passiveSmall τpos room leafBudget
      capSite capDonor (smallPanel C nd S.remain) sizes
  exact later S maximal run prior clear empty (Nat.lt_of_not_ge small)

end Layout

namespace Paper
open SafePairs SafePairs.Native
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

theorem core_of_large_debris (n e₀ n₀ : Nat) (large : jointOrder n₀≤n)
    (e : actualScale≤e₀) (u : actualScale≤n)
    (far : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (_light : ∀ x,κ*load (sort_family U.regular) (binTop U) x+n≤2*(κ*n))
      (A : FarLayout U), A.plan.LargeDebris (RosterSource.far A.joined) farHeight (actualFarK n))
    (near : ∀ {g : Nat} {F : Family g} (U : NormalLedger F n e₀)
      (A : NearLayout U), A.plan.LargeDebris (RosterSource.near A.origins) nearHeight n) :
    NormalCoreBranch (coreFactor e₀) n := by
  have order := (joint_order_ok n₀ large).1
  have sz := Nat.le_trans (Nat.le_max_left ..) order
  have profile := rates (joint_density_ok e₀).1
  have sc := profile.setup sz
  have stock := bounded_core (show 0<R by decide +kernel) (Nat.le_trans (Nat.le_max_right ..) order)
  have big : 2*10^220≤n := Nat.le_trans
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) u
  have natK : n≤actualFarK n := by
    unfold actualFarK
    have h := Nat.div_le_self n κ
    omega
  have bothK : actualFarK n≤4*n := Nat.le_trans (Nat.sub_le ..) (by omega)
  apply core_of_actual n e₀ n₀ large e u
  · intro g F U light A
    obtain ⟨_,s⟩ := U.ledger.input profile sz
    have pass := actual_ledger_margin U A.plan rfl (show farRate≤farRate from Rat.le_refl) e u sc natK bothK
    have rest := actual_rest_margin A.plan (show farRate≤farRate from Rat.le_refl)
    have margin : 10000*(A.plan.exceptionActive.length+width n R)≤A.plan.restLabels.length := by
      change 10000*((A.plan.roster.debris.map (activeHost _)).length+width n R)≤_
      rw [List.length_map]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide +kernel : 10000≤10^108)) rest
    have tips := pass.2.2.1
    have heights := actual_far_debit big
    exact A.plan.debris_cases _ sc (A.joined.accepted s _ U.ledger.original_ids.2 stock)
      (by decide +kernel) pass.1 pass.2.1 margin (by simpa only [exceptionActive,List.length_map] using tips)
      heights.1 heights.2 (fun C nd sub => actual_small_panel A.plan nd sub pass.1 natK)
      (actual_far_debris_size A light) (far U light A)
  · intro g F U A
    obtain ⟨_,s⟩ := U.ledger.input profile sz
    have beta : farRate≤nearRate := by decide +kernel
    have pass := actual_ledger_margin U A.plan rfl beta e u sc (Nat.le_refl _) (by omega : n≤4*n)
    have rest := actual_rest_margin A.plan beta
    have margin : 10000*(A.plan.exceptionActive.length+width n R)≤A.plan.restLabels.length := by
      change 10000*((A.plan.roster.debris.map (activeHost _)).length+width n R)≤_
      rw [List.length_map]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide +kernel : 10000≤10^108)) rest
    have tips := pass.2.2.1
    have heights := actual_near_debit n
    exact A.plan.debris_cases _ sc (A.base_accepted s U.ledger.original_ids.2 stock profile.k0)
      (by decide +kernel) pass.1 pass.2.1 margin (by simpa only [exceptionActive,List.length_map] using tips)
      heights.1 heights.2 (fun C nd sub => actual_small_panel A.plan nd sub pass.1 (Nat.le_refl _))
      (actual_near_debris_size A s) (near U A)

end Paper
end BHPT.SmallCore.Regular
