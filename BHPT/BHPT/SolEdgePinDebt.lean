module
public import BHPT.SolEdgePinSlice

@[expose] public section

/-! Cover exceptional pin profiles by the original bad-guest job count;
this count uses disjoint original chambers, not the atom-size cap. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinColor Coins Nibble Decomp
variable {g K v n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (J : TipBook R X n)
    {limit : Fin g→Nat} (cost : D.Costed w v limit)

include cost in
theorem guest_job_count (i : Fin g) : (D.atGuest i).length≤(F i).order := by
  have p := Tariff.image_le (nd (D.here i)) (List.finRange (F i).order)
    (D.chamber i) (fun _ => 1) (fun _ => 1)
    (fun _ _ _ _ => List.mem_finRange _) (fun _ m => D.chamber_nodup m)
    (fun _ m _ n _ => cost.identify (mem_vertices.mp m) (mem_vertices.mp n))
    (fun a m => by
      rw [DegreeLedger.sum_map_const,Nat.one_mul]
      exact D.chamber_pos m)
  simpa [DegreeLedger.sum_map_const,atGuest] using p

include cost in
open scoped Classical in
theorem bad_job_mass (B : List (Fin g)) (c : Rat) (c0 : 0≤c)
    (within : ∀ i,(F i).order≤v) :
    ((List.finRange D.jobs.length).map fun a => if (D.job a).1∈B then c else 0).sum
      ≤ (B.length:Rat)*(v:Rat)*c := by
  classical
  rw [←BulkBoard.all_guests]
  let f : Fin g → Rat := fun i => if i∈B then (v:Rat)*c else 0
  have cnt := rat_sum_map_le (List.finRange g)
      (fun i => ((D.atGuest i).map fun a => if (D.job a).1∈B then c else 0).sum)
      f (fun i _ => by
        have eq := List.map_congr_left (l:=D.atGuest i)
          (f:=fun a => if (D.job a).1∈B then c else 0)
          (g:=fun _ => if i∈B then c else 0)
          (fun a ma => by rw [(mem_vertices (P:=D.here i)).mp ma])
        rw [eq,rat_sum_const]
        unfold f
        by_cases p : i∈B
        · simp only [p,ite_true]
          have cv := Rat.natCast_le_natCast.mpr
            (Nat.le_trans (guest_job_count (D:=D) cost i) (within i))
          exact Rat.mul_le_mul_of_nonneg_right cv c0
        · simp only [p,ite_false,Rat.mul_zero,Rat.le_refl])
  refine Rat.le_trans cnt ?_
  let L := (List.finRange g).filter (fun i => decide (i∈B))
  have eq : ((List.finRange g).map f).sum=(L.length:Rat)*((v:Rat)*c) := by
    rw [←rat_sum_const]
    unfold L f
    rw [sum_filter_as_ite]
    simp only [decide_eq_true_eq]
  rw [eq,Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.mul_nonneg Rat.natCast_nonneg c0)
  apply Rat.natCast_le_natCast.mpr
  exact List.Nodup.length_le_of_subset ((List.nodup_finRange g).filter _)
    (fun i m => of_decide_eq_true (List.mem_filter.mp m).2)

theorem native_excess_cap (h : X.HostHub) (z : Fin v) :
    X.nativePinExcess J h z≤J.M := by
  dsimp only [nativePinExcess]
  split
  · have h1 := (J.book.pin.absolute h.val.site z).2
    have p := (J.law (some h.val.site)).first_pos z
    grind
  · have m := J.m1
    grind

private theorem owner_guest_of_held {a : Fin D.jobs.length} {h : X.HostHub} (held : R.Held X a h) :
    h.val.guest=(D.job a).1 := by
  obtain ⟨j,u,_⟩ := held
  exact (X.hub_guest h).trans u

include cost in
theorem native_pin_drift_cap (z y : Fin v) (α : Rat) (α0 : 0≤α)
    (rate : (v:Rat)*J.seat.p≤α) :
    X.pinDriftBill (X.nativePinExcess J) J.seat z y ≤
      (J.book.badGuests.length:Rat)*(v:Rat)*(J.M*α) := by
  classical
  have M0 : 0≤J.M := by have m := J.m1; grind
  have c0 := Rat.mul_nonneg M0 α0
  refine Rat.le_trans ?_ (bad_job_mass cost J.book.badGuests (J.M*α) c0
    (fun i => Nat.le_trans (J.size i) (by have o := J.order; omega)))
  unfold pinDriftBill
  rw [rat_sum_map_swap]
  apply rat_sum_map_le
  intro a _
  by_cases e : ∃ h,R.Held X a h
  · obtain ⟨h,m⟩ := e
    have nd : X.hub.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
      (fun _ _ ne eq => ne (congrArg hubKey eq)) X.hub_key_nd
    have an : X.hub.attach.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) Subtype.val
      (fun _ _ ne eq => ne (congrArg Subtype.val eq)) (by rwa [List.attach_map_subtype_val])
    let q (k : X.HostHub) := X.nativePinExcess J k z*((v:Rat)*(J.seat.law a).forward z y)
    have one := Lens.one_site _ an (List.mem_attach _ h) q
    have eq : (X.hub.attach.map (fun k => if R.Held X a k then q k else 0)).sum=q h := by
      apply Eq.trans _ one
      congr 1
      apply List.map_congr_left
      intro k _
      by_cases hk : k=h
      · subst k
        simp [m]
      · have no : ¬R.Held X a k := fun t => hk (R.held_unique X t m)
        simp [no,hk]
    change (X.hub.attach.map (fun k => if R.Held X a k then q k else 0)).sum≤_
    rw [eq]
    by_cases bad : (D.job a).1∈J.book.badGuests
    · rw [ite_eq_left bad]
      have nf : 0≤(v:Rat)*(J.seat.law a).forward z y :=
        Rat.mul_nonneg Rat.natCast_nonneg (forward_nonneg _ _ _)
      have amp : (v:Rat)*(J.seat.law a).forward z y≤α := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left
          ((J.seat.trials a).transition true z y) Rat.natCast_nonneg) rate
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (X.native_excess_cap J h z) nf)
        (Rat.mul_le_mul_of_nonneg_left amp M0)
    · rw [ite_eq_right bad]
      unfold q
      rw [X.native_pin_excess_good J h z (by rwa [X.owner_guest_of_held m]),Rat.zero_mul]
      exact Rat.le_refl
  · have zero := List.map_congr_left (l:=X.hub.attach)
      (f:=fun h => if R.Held X a h then X.nativePinExcess J h z*((v:Rat)*(J.seat.law a).forward z y) else 0)
      (g:=fun _ => 0)
      (fun h _ => ite_eq_right (fun t => e ⟨h,t⟩))
    rw [zero,rat_sum_const,Rat.mul_zero]
    split
    · exact c0
    · exact Rat.le_refl

open scoped Classical in
theorem pin_slice_le_target (S : SeatPlan R v) (f : Edge v) :
    X.pinSlice S f.low f.high+X.pinSlice S f.high f.low≤S.pairTarget f := by
  rw [X.pin_slice_split S]
  have p := sum_nonneg (List.finRange D.jobs.length) (fun a =>
    if 0<(D.job a).2.fixed.length then
      if ∃ h,R.Held X a h then 0 else BulkBoard.joint (S.law a) f.low f.high
    else 0) (fun a _ => by
      split <;> (try split)
      all_goals first | exact Rat.le_refl | exact Rat.add_nonneg ((S.law a).joint_nonneg _) ((S.law a).joint_nonneg _))
  grind

include cost in
theorem native_pair_target_cap (f : Edge v) :
    J.seat.pairTarget f≤(g:Rat)*(v:Rat)*(4*J.M) := by
  classical
  unfold SeatPlan.pairTarget
  have M0 : 0≤J.M := by have m := J.m1; grind
  have c0 := Rat.mul_nonneg (by decide : (0:Rat)≤4) M0
  refine Rat.le_trans (b:=((List.finRange D.jobs.length).map (fun _ => 4*J.M)).sum) ?_ ?_
  · apply rat_sum_map_le
    intro a _
    split
    · have t := (J.bounded a).joint f.low f.high
      have u := (J.bounded a).joint f.high f.low
      unfold BulkBoard.joint
      grind
    · exact c0
  · have mass := bad_job_mass cost (List.finRange g) (4*J.M) c0
      (fun i => Nat.le_trans (J.size i) (by have o := J.order; omega))
    simp only [List.mem_finRange,ite_true,List.length_finRange] at mass
    exact mass

include cost in
/-- The entire pin excess paid above its true slice, with a K-free count.
The common inflation surcharge is stated against the uninflated target;
no nonexistent repayment from unseen pin draws is used. -/
theorem native_pin_extra_cap {c : Nat} {P : BulkPaint v g c}
    {A : BulkHubOffer P X.hub} (M : BulkSelection A)
    (f : Edge v) (α : Rat) (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    (ζ0 : 0≤M.ζ) :
    M.ζ*(X.pinSlice J.seat f.low f.high+X.pinSlice J.seat f.high f.low) +
      (1+M.ζ)*(X.pinDriftBill (X.nativePinExcess J) J.seat f.low f.high +
        X.pinDriftBill (X.nativePinExcess J) J.seat f.high f.low) ≤
    M.ζ*J.seat.pairTarget f +
      (1+M.ζ)*(2*(J.book.badGuests.length:Rat)*(v:Rat)*(J.M*α)) := by
  have s := Rat.mul_le_mul_of_nonneg_left (X.pin_slice_le_target J.seat f) ζ0
  have m := X.native_pin_drift_cap J cost f.low f.high α α0 rate
  have n := X.native_pin_drift_cap J cost f.high f.low α α0 rate
  have d := Rat.mul_le_mul_of_nonneg_left (rat_add_le m n) M.z
  grind

include cost in
theorem native_pin_extra_uniform {c : Nat} {P : BulkPaint v g c}
    {A : BulkHubOffer P X.hub} (M : BulkSelection A)
    (f : Edge v) (α : Rat) (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    (ζ0 : 0≤M.ζ) {d₀ : Nat}
    (degree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤d₀) :
    M.ζ*(X.pinSlice J.seat f.low f.high+X.pinSlice J.seat f.high f.low) +
      (1+M.ζ)*(X.pinDriftBill (X.nativePinExcess J) J.seat f.low f.high +
        X.pinDriftBill (X.nativePinExcess J) J.seat f.high f.low) ≤
    M.ζ*((g:Rat)*(v:Rat)*(4*J.M)) +
      (1+M.ζ)*(2*((J.a*d₀:Nat):Rat)*(v:Rat)*(J.M*α)) := by
  refine Rat.le_trans (X.native_pin_extra_cap J cost M f α α0 rate ζ0) (rat_add_le
    (Rat.mul_le_mul_of_nonneg_left (X.native_pair_target_cap J cost f) ζ0) ?_)
  have j := Rat.natCast_le_natCast.mpr (J.book.few_bad degree)
  have M0 : 0≤J.M := by have m := J.m1; grind
  exact Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left j (by decide))
        Rat.natCast_nonneg) (Rat.mul_nonneg M0 α0)) M.z


section Receipts
variable {c d r : Nat} {P : BulkPaint v g c} {A : BulkHubOffer P X.hub}
    (M : BulkSelection A) {home : List (HubPlacement v g)}
    (Q : BulkGround (rosterHome home) d) (I : BulkInk c)
    {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (cap : Rat) (cap0 : 0≤cap) (small : ∀ y z,∀ h∈X.hub,
      Box (X.oppositeCoeff (P:=P) Q I J.seat y z h) cap)

include cost in
theorem native_physical_pin_paid {α ρ : Rat} (supply : InkSupply P I Q ρ)
    (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α) (profile : A.profile=J.book.pin.O)
    (ζ0 : 0≤M.ζ) (f : Edge v) (δ e : Rat) {d₀ : Nat}
    (hostdegree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤d₀)
    (read₁ : (X.physicalPinColumn (A:=A) Q I J.seat D₀ degree cap cap0 small f.low f.high).Read
      P M.d M.k M.ω M.σ δ e)
    (read₂ : (X.physicalPinColumn (A:=A) Q I J.seat D₀ degree cap cap0 small f.high f.low).Read
      P M.d M.k M.ω M.σ δ e) :
    (v:Rat)^2*X.forecast (M.namedStock same)
      (J.seat.pairProbe Q P I (BulkGauge.state P M.d M.k M.ω) M.σ f) -
      (X.pinSlice J.seat f.low f.high+X.pinSlice J.seat f.high f.low) ≤
      M.ζ*((g:Rat)*(v:Rat)*(4*J.M)) +
      (1+M.ζ)*(2*((J.a*d₀:Nat):Rat)*(v:Rat)*(J.M*α)) +
      (v:Rat)^2*(X.pinPaintToll (A:=A) Q I J.seat D₀ degree cap cap0 small δ e f.low f.high +
        X.pinPaintToll (A:=A) Q I J.seat D₀ degree cap cap0 small δ e f.high f.low) := by
  have h := X.native_physical_pin_slice J M Q I same D₀ degree cap cap0 small cost
    supply pos α0 rate profile f δ e read₁ read₂
  have b := X.native_pin_extra_uniform J cost M f α α0 rate ζ0 hostdegree
  grind

end Receipts

end BHPT.AtomPrep.AtomDecomposition.Scaffold
