module
public import BHPT.SolEdgePinForecast

@[expose] public section

/-! Reindex the conditional pin center by actual primary jobs, rather
than by the names obtained after sampling the ordered pin bank. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinColor Coins Nibble Decomp
variable {g K v : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v)

private theorem port_sum_one {i : Fin g} (a : Fin D.jobs.length)
    (x : Fin (F i).order) (w : Rat) :
    ((R.roster i .primary [] a).map fun y => if decide (x=y) then w else 0).sum =
      if x∈R.roster i .primary [] a then w else 0 := by
  classical
  by_cases m : x∈R.roster i .primary [] a
  · rw [ite_eq_left m]
    have s := Lens.one_site (R.roster i .primary [] a)
      (by rw [R.roster_here]; exact R.port_nodup i .primary a) m (fun _ => w)
    apply Eq.trans _ s
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    by_cases e : x=y
    · simp [e]
    · simp [e,Ne.symm e]
  · rw [ite_eq_right m]
    have eq : ((R.roster i .primary [] a).map
        fun y => if decide (x=y) then w else 0) = (R.roster i .primary [] a).map (fun _ => 0) :=
      List.map_congr_left (fun y my => by
        by_cases e : x=y
        · exact False.elim (m (e.symm ▸ my))
        · simp [e])
    rw [eq,rat_sum_const,Rat.mul_zero]

open scoped Classical in
theorem primary_price_jobs (R : D.Expansion) (q : Fin D.jobs.length → Rat)
    (i : Fin g) (x : Fin (F i).order) :
    BulkBoard.priceAt R q i x =
      ((List.finRange D.jobs.length).map fun a =>
        if (D.job a).1=i ∧ x∈R.roster i .primary [] a then q a else 0).sum := by
  classical
  rw [BulkBoard.priceAt,R.post_at]
  simp only [atGuest,vertices,sum_filter_as_ite,decide_eq_true_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases eq : (D.job a).1=i
  · simp only [here,eq,true_and,ite_true]
    have step := port_sum_one (R:=R) a x (q a)
    simpa only [decide_eq_true_eq] using step
  · simp only [here,eq,false_and,ite_false]

private theorem held_idx_unique {h : X.HostHub} {a : Fin D.jobs.length}
    {j k : Fin h.val.pins} (u : (X.pinSite h j).1=(D.job a).1)
    (t : (X.pinSite h k).1=(D.job a).1)
    (p : (X.pinSite h j).2∈R.roster (X.pinSite h j).1 .primary [] a)
    (q : (X.pinSite h k).2∈R.roster (X.pinSite h k).1 .primary [] a) : j=k := by
  have same (s t : FamilyAnchorSite F)
      (si : s.1=(D.job a).1) (ti : t.1=(D.job a).1)
      (sm : s.2∈R.roster s.1 .primary [] a)
      (tm : t.2∈R.roster t.1 .primary [] a) : s=t := by
    rcases s with ⟨i,x⟩; rcases t with ⟨j,y⟩
    change i=_ at si
    change j=_ at ti
    subst i j
    rw [R.roster_here,R.primary_iff] at sm tm
    obtain ⟨_,rfl⟩ := sm
    obtain ⟨_,rfl⟩ := tm
    rfl
  exact Fin.ext ((X.pin_site_unique (same _ _ u t p q)).2)

open scoped Classical in
theorem pin_mass_primary_jobs (S : SeatPlan R v) (h : X.HostHub) (z y : Fin v) :
    X.plainPinMass S h z y =
      ((List.finRange D.jobs.length).map fun a =>
        if R.Held X a h then (v:Rat)*(S.law a).forward z y else 0).sum := by
  classical
  simp only [plainPinMass,pinFareMass,primary_price_jobs]
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases held : R.Held X a h
  · rw [ite_eq_left held]
    obtain ⟨j,jg,jm⟩ := held
    apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange h.val.pins) (List.mem_finRange j)
      (fun _ => (v:Rat)*(S.law a).forward z y))
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases eq : k=j
    · subst k
      simp [jg,jm]
    · have no : ¬ ((D.job a).1=(X.pinSite h k).1 ∧
          (X.pinSite h k).2∈R.roster (X.pinSite h k).1 .primary [] a) := fun c =>
        eq (X.held_idx_unique c.1.symm jg c.2 jm)
      simp only [eq,no,ite_false]
  · rw [ite_eq_right held]
    have eq := List.map_congr_left (l:=List.finRange h.val.pins)
      (f:=fun j => if (D.job a).1=(X.pinSite h j).1 ∧
        (X.pinSite h j).2∈R.roster (X.pinSite h j).1 .primary [] a
        then (v:Rat)*(S.law a).forward z y else 0)
      (g:=fun _ => 0) (fun j _ => ite_eq_right (fun k => held ⟨j,k.1.symm,k.2⟩))
    rw [eq,rat_sum_const,Rat.mul_zero]

open scoped Classical in
noncomputable def pinSlice (S : SeatPlan R v) (z y : Fin v) : Rat :=
  ((List.finRange D.jobs.length).map fun a =>
    if ∃ h,R.Held X a h then (S.law a).joint (z,y) else 0).sum

private theorem held_has_primary {a : Fin D.jobs.length} {h : X.HostHub} (e : R.Held X a h) :
    0<(D.job a).2.fixed.length := by
  obtain ⟨j,guest,port⟩ := e
  generalize s : X.pinSite h j = site at guest port
  rcases site with ⟨i,x⟩
  change i=_ at guest
  subst i
  rw [R.roster_here,R.primary_iff] at port
  obtain ⟨b,_⟩ := port
  omega

open scoped Classical in
theorem pin_slice_split (S : SeatPlan R v) (f : Edge v) :
    S.pairTarget f = X.pinSlice S f.low f.high + X.pinSlice S f.high f.low +
    ((List.finRange D.jobs.length).map fun a =>
      if 0<(D.job a).2.fixed.length then
        if ∃ h,R.Held X a h then 0 else BulkBoard.joint (S.law a) f.low f.high
      else 0).sum := by
  classical
  rw [SeatPlan.pairTarget,pinSlice,pinSlice,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases e : ∃ h,R.Held X a h
  · simp only [e,X.held_has_primary (Classical.choose_spec e),ite_true,Rat.add_zero,BulkBoard.joint]
  · simp only [e,ite_false,Rat.zero_add]

open scoped Classical in
theorem pin_slice_by_hub (S : SeatPlan R v) (z y : Fin v) :
    (X.hub.attach.map fun h =>
      ((List.finRange D.jobs.length).map fun a =>
        if R.Held X a h then (S.law a).joint (z,y) else 0).sum).sum =
      X.pinSlice S z y := by
  classical
  rw [rat_sum_map_swap,pinSlice]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases e : ∃ h,R.Held X a h
  · rw [ite_eq_left e]
    obtain ⟨h,m⟩ := e
    have nd : X.hub.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
      (fun _ _ ne eq => ne (congrArg hubKey eq)) X.hub_key_nd
    have an : X.hub.attach.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) Subtype.val
      (fun _ _ ne eq => ne (congrArg Subtype.val eq)) (by rwa [List.attach_map_subtype_val])
    have one := Lens.one_site X.hub.attach an
      (List.mem_attach _ h) (fun _ => (S.law a).joint (z,y))
    apply Eq.trans _ one
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases p : u=h
    · subst u
      simp [m]
    · have no : ¬R.Held X a u := fun o => p (R.held_unique X o m)
      simp [no,p]
  · rw [ite_eq_right e]
    have zero := List.map_congr_left (l:=X.hub.attach)
      (f:=fun h => if R.Held X a h then (S.law a).joint (z,y) else 0)
      (g:=fun _ => 0) (fun h _ => ite_eq_right (fun t => e ⟨h,t⟩))
    rw [zero,rat_sum_const,Rat.mul_zero]


section Guarded
variable {c d r : Nat} {P : BulkPaint v g c} {A : BulkHubOffer P X.hub}
    (M : BulkSelection A) {home : List (HubPlacement v g)}
    (Q : BulkGround (rosterHome home) d) (S : SeatPlan R v)

open scoped Classical in
noncomputable def guardedProfile (h : X.HostHub) (y z : Fin v) : Rat :=
  if Q.common h.val.guest [y] ∧ (h.val.site≠z ∧ A.mask h.val z=true)
  then A.profile h.val.site z else 0

open scoped Classical in
theorem scaled_guarded_pin_center (y z : Fin v) :
    (v:Rat)^2 * X.guardedPinCenter M Q S y z =
      (1+M.ζ)*(X.hub.attach.map fun h =>
        ((List.finRange D.jobs.length).map fun a =>
          if R.Held X a h then X.guardedProfile (A:=A) Q h y z *
            ((v:Rat)*(S.law a).forward z y) else 0).sum).sum := by
  classical
  rw [guardedPinCenter,←rat_sum_map_scale,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  let E := List.finRange D.jobs.length
  let w := fun a : Fin D.jobs.length => (v:Rat)*(S.law a).forward z y
  have fac : ((E.map fun a => if R.Held X a h then
       X.guardedProfile (A:=A) Q h y z * w a else 0).sum) =
      X.guardedProfile (A:=A) Q h y z * (E.map fun a => if R.Held X a h then w a else 0).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    split
    · rfl
    · exact (Rat.mul_zero _).symm
  rw [fac,←X.pin_mass_primary_jobs S h z y]
  unfold pinCenterWeight guardedProfile targetCredit rosterBase
  by_cases common : Q.common h.val.guest [y]
  · by_cases mask : h.val.site≠z ∧ A.mask h.val z=true
    · simp only [common,mask,true_and,ite_true]
      have hv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr A.order))
      have hp := Rat.mul_inv_cancel (h.val.pins:Rat)
        (Rat.ne_of_gt (Rat.natCast_pos.mpr (A.active _ h.property)))
      rw [Rat.pow_succ,Rat.pow_one]
      grind
    · simp [common,mask,Rat.mul_zero]
  · simp [common,Rat.zero_mul,Rat.mul_zero]

open scoped Classical in
noncomputable def pinDriftBill (Δ : X.HostHub→Fin v→Rat) (S : SeatPlan R v) (z y : Fin v) : Rat :=
  (X.hub.attach.map fun h =>
    ((List.finRange D.jobs.length).map fun a =>
      if R.Held X a h then Δ h z*((v:Rat)*(S.law a).forward z y) else 0).sum).sum

private theorem primary_joint_eq (S : SeatPlan R v) (a : Fin D.jobs.length) (z y : Fin v) :
    (S.law a).first z*((v:Rat)*(S.law a).forward z y)=(S.law a).joint (z,y) := by
  unfold EdgeLaw.forward
  have n := Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr (S.trials a).order_pos)
    ((S.law a).first_pos z))
  rw [←Rat.mul_assoc,Rat.mul_comm ((S.law a).first z),Rat.mul_comm,Rat.div_mul_cancel n]

theorem scaled_guarded_pin_upper (y z : Fin v) (Δ : X.HostHub→Fin v→Rat)
    (diff : ∀ h a, R.Held X a h → A.profile h.val.site z≤(S.law a).first z+Δ h z)
    (nonneg : ∀ h,0≤Δ h z) :
    (v:Rat)^2*X.guardedPinCenter M Q S y z ≤
      (1+M.ζ)*(X.pinSlice S z y+X.pinDriftBill Δ S z y) := by
  classical
  rw [X.scaled_guarded_pin_center M Q S y z,←X.pin_slice_by_hub S z y,pinDriftBill,
    ←rat_sum_map_add]
  apply Rat.mul_le_mul_of_nonneg_left _ M.z
  apply rat_sum_map_le
  intro h _
  rw [←rat_sum_map_add]
  apply rat_sum_map_le
  intro a _
  by_cases held : R.Held X a h
  · simp only [held,ite_true]
    have pre : X.guardedProfile (A:=A) Q h y z≤(S.law a).first z+Δ h z := by
      unfold guardedProfile
      split
      · exact diff _ _ held
      · exact Rat.add_nonneg (Rat.le_of_lt ((S.law a).first_pos z)) (nonneg h)
    have p := Rat.mul_le_mul_of_nonneg_right pre
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) (forward_nonneg (S.law a) z y))
    rw [Rat.add_mul,primary_joint_eq] at p
    exact p
  · simp [held,Rat.zero_add]


include A in
theorem pin_center_weight_nonneg (y z : Fin v) (h : X.HostHub) :
    0≤X.pinCenterWeight Q S y z h := by
  unfold pinCenterWeight
  split
  · apply Rat.mul_nonneg
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order))
    · apply Rat.mul_nonneg
      · rw [X.pin_mass_primary_jobs S h z y]
        apply sum_nonneg
        intro a _
        split
        · exact Rat.mul_nonneg Rat.natCast_nonneg (forward_nonneg (S.law a) z y)
        · exact Rat.le_refl
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (A.active _ h.property)))
  · exact Rat.le_refl

variable {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r) (I : BulkInk c)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ y z,∀ h∈X.hub,
      Box (X.oppositeCoeff (P:=P) Q I S y z h) cap)

/-- The actual pre-injection pair forecast, with the ordinary opposite-slot
factor still on each receipt, is paid by the true pin-owned slice of the
primary-job ledger. Inflation, profile drift, and sampler toll are separate. -/
theorem physical_pin_slice_of_receipts (f : Edge v) (δ e : Rat)
    (Δ : X.HostHub→Fin v→Rat)
    (diff : ∀ h a z,R.Held X a h → A.profile h.val.site z≤(S.law a).first z+Δ h z)
    (Δ0 : ∀ h z,0≤Δ h z)
    (nonneg : ∀ y z i x,0≤BulkBoard.preAnchorArrivalFare Q P I
      (BulkGauge.state P M.d M.k M.ω) M.σ S y z i x)
    (density : ∀ y h,h∈X.hub→Q.common h.guest [y] →
      P.density (guestSlotPort h.guest y,I.ordinarySlot)≠0)
    (w0 : ∀ y z (h : X.HostHub),0≤X.pinCenterWeight Q S y z h)
    (read₁ : (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small f.low f.high).Read
      P M.d M.k M.ω M.σ δ e)
    (read₂ : (X.physicalPinColumn (A:=A) Q I S D₀ degree cap cap0 small f.high f.low).Read
      P M.d M.k M.ω M.σ δ e) :
    (v:Rat)^2*X.forecast (M.namedStock same)
      (S.pairProbe Q P I (BulkGauge.state P M.d M.k M.ω) M.σ f) ≤
      (1+M.ζ)*(X.pinSlice S f.low f.high+X.pinSlice S f.high f.low) +
      (1+M.ζ)*(X.pinDriftBill Δ S f.low f.high+X.pinDriftBill Δ S f.high f.low) +
      (v:Rat)^2*(X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small δ e f.low f.high +
        X.pinPaintToll (A:=A) Q I S D₀ degree cap cap0 small δ e f.high f.low) := by
  have h := X.physical_pin_guarded_of_receipts M same Q I S D₀ degree cap cap0 small f δ e
    nonneg density w0 read₁ read₂
  have p := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  have hi := X.scaled_guarded_pin_upper M Q S f.low f.high Δ (fun o a m => diff o a _ m) (fun h => Δ0 h _)
  have lo := X.scaled_guarded_pin_upper M Q S f.high f.low Δ (fun o a m => diff o a _ m) (fun h => Δ0 h _)
  grind


end Guarded

section NativeProfile
variable {n : Nat} (J : TipBook R X n)

open scoped Classical in
noncomputable def nativePinExcess (h : X.HostHub) (z : Fin v) : Rat :=
  let excess := J.book.pin.O h.val.site z - (J.law (some h.val.site)).first z
  if 0≤excess then excess else 0

theorem native_pin_excess_nonneg (h : X.HostHub) (z : Fin v) :
    0≤X.nativePinExcess J h z := by
  dsimp only [nativePinExcess]
  split
  · assumption
  · exact Rat.le_refl

theorem native_profile_upper (h : X.HostHub) (a : Fin D.jobs.length)
    (z : Fin v) (held : R.Held X a h) :
    J.book.pin.O h.val.site z≤(J.seat.law a).first z+X.nativePinExcess J h z := by
  change J.book.pin.O h.val.site z≤(J.law (R.pinType X a)).first z+_
  rw [R.has_type X held]
  dsimp only [nativePinExcess]
  split <;> grind

/-- Physical profile distortion is confined to the original exceptional
source families, not to a late bad event on the realized pin injection. -/
theorem native_pin_excess_good (h : X.HostHub) (z : Fin v)
    (good : h.val.guest∉J.book.badGuests) : X.nativePinExcess J h z=0 := by
  have allowed := J.book.healthy J.regular h.property h.val.guest rfl good
  have eq := J.book.regular_pin_matches J.v0 J.b0 J.b1 J.m1 h.val.site allowed
  dsimp only [nativePinExcess,TipBook.law]
  simp only [eq,Rat.sub_self,ite_self]

variable {c d r w : Nat} {P : BulkPaint v g c} {A : BulkHubOffer P X.hub}
    (M : BulkSelection A) {home : List (HubPlacement v g)}
    (Q : BulkGround (rosterHome home) d) (I : BulkInk c)
    {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ y z,∀ h∈X.hub,
      Box (X.oppositeCoeff (P:=P) Q I J.seat y z h) cap)

theorem native_physical_pin_slice {limit : Fin g→Nat} (cost : D.Costed w v limit)
    {α ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α)
    (rate : (v:Rat)*J.seat.p≤α) (profile : A.profile=J.book.pin.O)
    (f : Edge v) (δ e : Rat)
    (read₁ : (X.physicalPinColumn (A:=A) Q I J.seat D₀ degree cap cap0 small f.low f.high).Read
      P M.d M.k M.ω M.σ δ e)
    (read₂ : (X.physicalPinColumn (A:=A) Q I J.seat D₀ degree cap cap0 small f.high f.low).Read
      P M.d M.k M.ω M.σ δ e) :
    (v:Rat)^2*X.forecast (M.namedStock same)
      (J.seat.pairProbe Q P I (BulkGauge.state P M.d M.k M.ω) M.σ f) ≤
      (1+M.ζ)*(X.pinSlice J.seat f.low f.high+X.pinSlice J.seat f.high f.low) +
      (1+M.ζ)*(X.pinDriftBill (X.nativePinExcess J) J.seat f.low f.high+
        X.pinDriftBill (X.nativePinExcess J) J.seat f.high f.low) +
      (v:Rat)^2*(X.pinPaintToll (A:=A) Q I J.seat D₀ degree cap cap0 small δ e f.low f.high +
        X.pinPaintToll (A:=A) Q I J.seat D₀ degree cap cap0 small δ e f.high f.low) := by
  apply X.physical_pin_slice_of_receipts M Q J.seat same I D₀ degree cap cap0 small
    f δ e (X.nativePinExcess J) _ (X.native_pin_excess_nonneg J) _ _
    (X.pin_center_weight_nonneg (A:=A) Q J.seat) read₁ read₂
  · intro h a z held
    rw [profile]
    exact X.native_profile_upper J h a z held
  · intro y z i x
    exact (J.seat.pin_under Q P I (BulkGauge.state P M.d M.k M.ω) M.σ cost
      J.same supply pos α0 rate y z i x).1
  · intro y h _ clear
    have lower := supply.fresh h.guest y (clear.1 _ (List.mem_cons_self ..)) _ (.inl rfl)
    exact Rat.ne_of_gt (by grind)


end NativeProfile

end BHPT.AtomPrep.AtomDecomposition.Scaffold
