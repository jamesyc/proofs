module
public import BHPT.PhysicalPrimaryCover

@[expose] public section

/-! The original hub ledger in job coordinates. Signed ideal
profiles at exceptionally clipped pairs are included, not assumed
nonnegative before the pin mask. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor Decomp
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) (R : D.Expansion) (z : Fin v)
    {L : Fin g→Nat} (cost : D.Costed w v L) (J : TipBook R X n)

theorem single_owned_site (a : Fin D.jobs.length) (h : X.HostHub)
    {j k : Fin h.val.pins} (jg : (X.pinSite h j).1=(D.job a).1)
    (kg : (X.pinSite h k).1=(D.job a).1)
    (jp : (X.pinSite h j).2∈R.roster (X.pinSite h j).1 .primary [] a)
    (kp : (X.pinSite h k).2∈R.roster (X.pinSite h k).1 .primary [] a) : j=k := by
  have e (s : FamilyAnchorSite F) (u : s.1=(D.job a).1)
      (m : s.2∈R.roster s.1 .primary [] a) :
      ∃ p, s=⟨(D.job a).1,(D.job a).2.fixed.get ⟨(R.origin a).primary,p⟩⟩ := by
    rcases s with ⟨i,x⟩
    change i=_ at u
    subst i
    rw [R.roster_here,R.primary_iff] at m
    obtain ⟨p,rfl⟩ := m
    exact ⟨p,rfl⟩
  obtain ⟨_,x⟩ := e _ jg jp
  obtain ⟨_,y⟩ := e _ kg kp
  exact Fin.ext ((X.pin_site_unique (x.trans y.symm)).2)

open scoped Classical in
theorem primary_row_mass (h : X.HostHub) :
    (X.wideRates R.primaryWeight).rowMass h.val =
      ((List.finRange D.jobs.length).map fun a=>if R.Held X a h then (1:Rat) else 0).sum := by
  classical
  rw [(X.wideRates R.primaryWeight).row_mass h,Orientation.series_map,cast_sum_nat]
  simp only [List.map_map,Function.comp_def,wideRates,pinRow,sitePrice,
    Expansion.primary_weight_exact,primary_price_jobs]
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases yes : R.Held X a h
  · rw [ite_eq_left yes]
    obtain ⟨j,hj,xj⟩ := yes
    apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange h.val.pins)
      (List.mem_finRange j) (fun _ => (1:Rat)))
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases same : k=j
    · subst k; simp [hj,xj]
    have no : ¬ ((D.job a).1=(X.pinSite h k).1 ∧
        (X.pinSite h k).2∈R.roster (X.pinSite h k).1 .primary [] a) :=
      fun p=>same (X.single_owned_site R a h p.1.symm hj p.2 xj)
    simp only [same,no,ite_false]
  rw [ite_eq_right yes]
  conv => rhs; rw [←Rat.mul_zero ((h.val.pins:Nat):Rat)]
  conv => rhs; rw [←show (List.finRange h.val.pins).length=h.val.pins from List.length_finRange,←rat_sum_const]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact ite_eq_right (fun p=>yes ⟨j,p.1.symm,p.2⟩)

noncomputable def primaryHubGoal (R : D.Expansion) (φ : Fin v→Fin v→Rat) (z : Fin v) :=
  (X.hub.map fun h=>φ h.site z*(X.wideRates R.primaryWeight).rowMass h).sum

open scoped Classical in
theorem primary_hub_ledger (φ : Fin v→Fin v→Rat) :
    X.primaryHubGoal R φ z = ((List.finRange D.jobs.length).map fun a=>
      (X.hub.attach.map fun h=>if R.Held X a h then φ h.val.site z else 0).sum).sum := by
  classical
  rw [primaryHubGoal,←List.attach_map_val]
  conv => rhs; rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  simp only [X.primary_row_mass R h,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split <;> first | exact Rat.mul_zero _ | exact Rat.mul_one _

open scoped Classical in
theorem held_profile (a : Fin D.jobs.length) (h : X.HostHub) (use : R.Held X a h) :
    (X.hub.attach.map fun k=>if R.Held X a k then J.book.pin.O k.val.site z else 0).sum =
      J.book.pin.O h.val.site z := by
  classical
  have nd : X.hub.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
    (fun _ _ ne eq => ne (congrArg hubKey eq)) X.hub_key_nd
  have an : X.hub.attach.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) Subtype.val
    (fun _ _ ne eq => ne (congrArg Subtype.val eq)) (by rwa [List.attach_map_subtype_val])
  apply Eq.trans _ (Lens.one_site X.hub.attach an (List.mem_attach _ h)
    (fun k => J.book.pin.O k.val.site z))
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  by_cases u : k=h
  · subst k; simp [use]
  have no : ¬R.Held X a k := fun t=>u (R.held_unique X t use)
  simp [u,no]

variable (sk : ∀ i,(D i).skeleton=(U i).skeleton)
    (old : ∀ i,(D i).old=(U i).old)

open scoped Classical in
include cost sk old in
theorem source_job_cover (a : Fin D.jobs.length) :
    (if 0<(D.job a).2.fixed.length then (J.seat.law a).first z else 0) ≤
      (if R.NewPrimary a then (J.law none).first z else 0)+
       (X.hub.attach.map fun h=>if R.Held X a h then J.book.pin.O h.val.site z else 0).sum+
      (if R.ExceptionalPrimary a then 2 else 0)+
       (if (D.job a).1∈J.book.badGuests then 2+J.M else 0) := by
  classical
  have b : 0≤(if R.ExceptionalPrimary a then (2:Rat) else 0) := by split <;> decide
  have d : 0≤(if (D.job a).1∈J.book.badGuests then 2+J.M else 0) := by
    have u := J.m1
    split <;> grind only
  have m := (J.bounded a).left z
  have j := J.k0
  by_cases owns : ∃ h,R.Held X a h
  · obtain ⟨h,yes⟩ := owns
    rw [X.held_profile R z J a h yes,
      ite_eq_right (fun r=>R.new_primary_not_held X old J.sound r ⟨h,yes⟩)]
    by_cases bad : (D.job a).1∈J.book.badGuests
    · have u := J.book.pin.absolute h.val.site z
      rw [ite_eq_left bad]
      unfold Box at u
      split <;> grind only
    have name : h.val.guest=(D.job a).1 := by
      obtain ⟨k,u,_⟩ := yes
      exact (X.hub_guest h).trans u
    have same : (J.seat.law a).first z=J.book.pin.O h.val.site z := by
      change (J.law (R.pinType X a)).first z=_
      rw [R.has_type X yes]
      have healthy := J.book.healthy J.regular h.property _ name bad
      exact congrFun (J.book.regular_pin_matches J.v0 J.b0 J.b1 J.m1 h.val.site healthy) _
    split <;> grind only
  have e : (X.hub.attach.map fun h=>if R.Held X a h then J.book.pin.O h.val.site z else 0).sum=0 := by
    have no : ∀ h,¬R.Held X a h := fun h t=> owns ⟨h,t⟩
    simp only [no,ite_false,rat_sum_const,Rat.mul_zero]
  rw [e]
  by_cases new : R.NewPrimary a
  · rw [ite_eq_left new,ite_eq_left (R.new_primary_has_port new)]
    have u : J.seat.law a = J.law none :=
      congrArg J.law (R.none_type X (fun h t=>owns ⟨h,t⟩))
    rw [u]; grind only
  rw [ite_eq_right new]
  split
  · rename_i pos
    have x := R.primary_cover X cost sk old pos
    rw [ite_eq_left ((x.resolve_left new).resolve_left owns)]
    grind only
  grind only

def sourceDebt (v g w b : Nat) (M : Rat) : Rat :=
  (g:Rat)*(2*(v:Rat)/(w:Rat))+(b:Rat)*(v:Rat)*(2+M)

include cost sk old in
theorem source_ideal_upper (w0 : 0<w) {c : Nat} (H : BulkBoard R v c)
    (seat : H.before=J.seat) :
    H.sourcePlan (fun _=>1) z ≤ R.rawPrimary ((J.law none).first z)+
      X.primaryHubGoal R J.book.pin.O z + sourceDebt v g w J.book.badGuests.length J.M := by
  classical
  have main := rat_sum_map_le (List.finRange D.jobs.length) _ _
    (fun a _=>X.source_job_cover R z cost J sk old a)
  rw [rat_sum_map_add,rat_sum_map_add,rat_sum_map_add] at main
  have spare := R.primary_outstanding z cost w0
  have bad := bad_job_mass cost J.book.badGuests (2+J.M) (by have m := J.m1;grind)
    (fun i=>Nat.le_trans (J.size i) (by have h:=J.order;omega))
  have eq : H.sourcePlan (fun _=>1) z=((List.finRange D.jobs.length).map fun a=>
      if 0<(D.job a).2.fixed.length then (J.seat.law a).first z else 0).sum := by
    unfold BulkBoard.sourcePlan
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have u : (H.cell a).source=J.seat.law a := congrFun (congrArg SeatPlan.law seat) a
    rw [u,Rat.mul_one]
    rfl
  rw [eq,R.raw_ledger cost _ J.sound,X.primary_hub_ledger R z,sourceDebt]
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
