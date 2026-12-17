module
public import BHPT.PhysicalPrimaryIdeal
public import BHPT.PathCaseAPrimaryReceipt

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble Decomp FamilyAnchorState NativeAnchorRun
variable {v g K w n A c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) {L : Fin g→Nat} (cost : D.Costed w v L)

theorem new_primary_not_held_original (X : U.Scaffold v) (old : ∀ i,(D i).old=(U i).old)
    (oldDisjoint : ∀ i x,x∈(D i).newOrder→x∉(D i).old) {a : Fin D.jobs.length} (m : R.NewPrimary a) :
    ¬ ∃ h,R.Held X a h := by
  rintro ⟨h,j,guest,port⟩
  obtain ⟨x,px,n⟩ := m
  have oldPin : (X.pinSite h j).2∈(U (X.pinSite h j).1).old := List.mem_append_right (U (X.pinSite h j).1).skeleton (X.pin_site_original h j)
  rw [←old] at oldPin
  generalize s : X.pinSite h j = site at guest port oldPin
  obtain ⟨i,q⟩ := site
  change i=_ at guest
  subst i
  rw [R.roster_here,R.primary_iff] at port px
  obtain ⟨_,rfl⟩ := port
  obtain ⟨_,rfl⟩ := px
  exact oldDisjoint _ _ n oldPin

open scoped Classical in
private theorem roster_new_original (a : Fin D.jobs.length) (q : Rat) :
    ((R.roster (D.job a).1 .primary [] a).map
      fun x => if decide (x∈(D (D.job a).1).newOrder) then q else 0).sum =
      if R.NewPrimary a then q else 0 := by
  classical
  let U := R.roster (D.job a).1 .primary [] a
  have le : U.length≤1 := by
    rw [show U=R.port (D.job a).1 .primary a from R.roster_here ..]
    exact R.primary_small _ _
  unfold NewPrimary
  change (U.map _).sum=@ite Rat (∃ x∈U,x∈(D (D.job a).1).newOrder) (Classical.propDecidable _) q 0
  cases e : U with
  | nil => simp
  | cons x s =>
    have snil : s=[] := by
      rw [e,List.length_cons] at le
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst s
    simp only [List.map_cons,List.map_nil,List.sum_singleton,List.mem_singleton,
      exists_eq_left,decide_eq_true_eq]

open scoped Classical in
include cost in
theorem new_price_original (oldDisjoint : ∀ i x,x∈(D i).newOrder→x∉(D i).old) (q : Fin D.jobs.length→Rat) (i : Fin g) :
    ((D i).newOrder.map fun x => BulkBoard.priceAt R q i x).sum =
      ((D.atGuest i).map fun a => if R.NewPrimary a then q a else 0).sum := by
  classical
  have b := R.post_mask cost i .primary [] (fun a _ => q a)
    (fun x => decide (x∈(D i).newOrder))
  have b' : (((D i).anchors.map (fun x => if decide (x∈(D i).newOrder)
      then R.post i .primary [] (fun a _ => q a) x else 0)).sum) =
      ((D i).newOrder.map fun x => BulkBoard.priceAt R q i x).sum := by
    rw [AnchorTopology.anchors,List.map_append,List.sum_append]
    have z : ((D i).old.map (fun x => if decide (x∈(D i).newOrder)
      then R.post i .primary [] (fun a _ => q a) x else 0))=(D i).old.map (fun _ => 0) := by
      apply List.map_congr_left
      intro x o
      have e : ¬ x∈(D i).newOrder := fun h => oldDisjoint i x h o
      simp [e]
    rw [z,rat_sum_const,Rat.mul_zero,Rat.zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x m
    rw [ite_eq_left (decide_eq_true m)]
    rfl
  rw [←b',b]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  have eq : (D.job a).1=i := (mem_vertices (P:=D.here i)).mp m
  subst i
  exact R.roster_new_original a (q a)

include cost in
open scoped Classical in
theorem raw_ledger_original (p : Rat) (oldDisjoint : ∀ i x,x∈(D i).newOrder→x∉(D i).old) :
    R.rawPrimary p=((List.finRange D.jobs.length).map fun a=>
      if R.NewPrimary a then p else 0).sum := by
  classical
  rw [rawPrimary,←BulkBoard.all_guests]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have eq : R.sourceCount i = ((D.atGuest i).map fun a => if R.NewPrimary a then (1:Rat) else 0).sum := by
    simpa only [sourceCount,primary_weight_exact] using R.new_price_original cost oldDisjoint (fun _=>1) i
  rw [eq,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split
  · exact Rat.mul_one _
  · exact Rat.mul_zero _

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor Decomp
variable {v g K n w A c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) (R : D.Expansion) (z : Fin v)
    {L : Fin g→Nat} (cost : D.Costed w v L)
open scoped Classical in
theorem held_profile_original (φ : Fin v→Fin v→Rat) (a : Fin D.jobs.length) (h : X.HostHub) (use : R.Held X a h) :
    (X.hub.attach.map fun k=>if R.Held X a k then φ k.val.site z else 0).sum =
      φ h.val.site z := by
  classical
  have nd : X.hub.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
    (fun _ _ ne eq => ne (congrArg hubKey eq)) X.hub_key_nd
  have an : X.hub.attach.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) Subtype.val
    (fun _ _ ne eq => ne (congrArg Subtype.val eq)) (by rwa [List.attach_map_subtype_val])
  apply Eq.trans _ (Lens.one_site X.hub.attach an (List.mem_attach _ h)
    (fun k => φ k.val.site z))
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  by_cases u : k=h
  · subst k; simp [use]
  have no : ¬R.Held X a k := fun t=>u (R.held_unique X t use)
  simp [u,no]



variable (B : BulkBoard R v c) {δ M : Rat} {V : LoadProfile v}
  (J : RosterJointBook X.hub n A δ M V) (I : PathCase.PTilt.Input v)
  (Q : PathJointBook J I) (F₀ : Rat)
  (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
  (laws : ∀ a,(B.cell a).source=Q.cutLaw I.positive δ0 δ1 M1 (R.pinType X a))
  (bound : ∀ a,(B.cell a).source.first z≤F₀)
  (regular : J.RegularSources)
  (sk : ∀ i,(D i).skeleton=(U i).skeleton)
  (old : ∀ i,(D i).old=(U i).old)
  (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)

include laws old disj in
theorem path_new_base (i : Fin g) (a : Fin D.jobs.length) (m : a∈D.atGuest i)
    (x : Fin (F i).order) (port : x∈R.roster i .primary [] a) (new : x∈(D i).newOrder) :
    (B.cell a).source.first=(J.law none).first := by
  have e : (D.job a).1=i := B.here m
  subst i
  have p : R.NewPrimary a := ⟨x,port,new⟩
  have none := R.none_type X (fun h held =>
    R.new_primary_not_held_original X old disj p ⟨h,held⟩)
  rw [laws,none,Q.first_preserved I.positive δ0 δ1 M1 Option.none J.normal_all]

open scoped Classical in
include cost laws bound regular sk old disj in
theorem path_source_job_cover (Fpos : 0≤F₀) (Mpos : 0≤M) (a : Fin D.jobs.length) :
    (if 0<(D.job a).2.fixed.length then (B.cell a).source.first z else 0) ≤
      (if R.NewPrimary a then (J.law none).first z else 0)+
      (X.hub.attach.map fun h=>if R.Held X a h then J.pin.O h.val.site z else 0).sum+
      (if R.ExceptionalPrimary a then F₀ else 0)+
      (if (D.job a).1∈J.badGuests then F₀+M else 0) := by
  classical
  have b : 0≤(if R.ExceptionalPrimary a then F₀ else 0) := by
    split
    · assumption
    · exact Rat.le_refl
  have d : 0≤(if (D.job a).1∈J.badGuests then F₀+M else 0) := by
    split
    · exact Rat.add_nonneg Fpos Mpos
    · exact Rat.le_refl
  have m := bound a
  by_cases owns : ∃ h,R.Held X a h
  · obtain ⟨h,yes⟩ := owns
    rw [X.held_profile_original R z J.pin.O a h yes,
      ite_eq_right (fun r=>R.new_primary_not_held_original X old disj r ⟨h,yes⟩)]
    by_cases bad : (D.job a).1∈J.badGuests
    · have u := (J.pin.absolute h.val.site z).1
      rw [ite_eq_left bad]
      split <;> grind
    have name : h.val.guest=(D.job a).1 := by
      obtain ⟨k,u,_⟩ := yes
      exact (X.hub_guest h).trans u
    have same : (B.cell a).source.first z=J.pin.O h.val.site z := by
      rw [laws,R.has_type X yes,
        Q.first_preserved I.positive δ0 δ1 M1 _ (J.healthy regular h.property _ name bad),J.coherent]
    have pos : 0<(D.job a).2.fixed.length := by
      obtain ⟨j,u,m⟩ := yes
      generalize es : X.pinSite h j=site at u m
      obtain ⟨t,q⟩ := site
      change t=(D.job a).1 at u
      subst t
      rw [R.roster_here,R.primary_iff] at m
      obtain ⟨x,_⟩ := m
      omega
    rw [ite_eq_left pos,same]
    grind only
  have e : (X.hub.attach.map fun h=>if R.Held X a h then J.pin.O h.val.site z else 0).sum=0 := by
    have no : ∀ h,¬R.Held X a h := fun h t=> owns ⟨h,t⟩
    simp only [no,ite_false,rat_sum_const,Rat.mul_zero]
  rw [e]
  by_cases new : R.NewPrimary a
  · rw [ite_eq_left new,ite_eq_left (R.new_primary_has_port new)]
    have u : (B.cell a).source.first=(J.law none).first := by
      rw [laws,R.none_type X (fun h t=>owns ⟨h,t⟩),Q.first_preserved I.positive δ0 δ1 M1 none J.normal_all]
    rw [u]; grind
  rw [ite_eq_right new]
  split
  · rename_i pos
    have x := R.primary_cover X cost sk old pos
    rw [ite_eq_left ((x.resolve_left new).resolve_left owns)]
    grind
  grind

include cost laws regular sk old disj in
theorem path_source_ideal_upper (w0 : 0<w) (M0 : 0≤M)
    (fit : ∀ i,(F i).order≤v) (half : ∀ a,(B.cell a).source.first z≤2) :
    B.sourcePlan (fun _=>1) z ≤ R.rawPrimary ((J.law none).first z)+
      X.primaryHubGoal R J.pin.O z + sourceDebt v g w J.badGuests.length M := by
  classical
  have main := rat_sum_map_le (List.finRange D.jobs.length) _ _
    (fun a _=>X.path_source_job_cover R z cost B J I Q 2 δ0 δ1 M1 laws half regular sk old disj (by decide) M0 a)
  rw [rat_sum_map_add,rat_sum_map_add,rat_sum_map_add] at main
  have spare := R.primary_outstanding z cost w0
  have bad := bad_job_mass cost J.badGuests (2+M) (by grind) fit
  have eq : B.sourcePlan (fun _=>1) z=((List.finRange D.jobs.length).map fun a=>
      if 0<(D.job a).2.fixed.length then (B.cell a).source.first z else 0).sum := by
    unfold BulkBoard.sourcePlan
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [Rat.mul_one]
    rfl
  rw [eq,R.raw_ledger_original cost _ disj,X.primary_hub_ledger R z,sourceDebt]
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
