module
public import BHPT.PhysicalMarkedDraw

@[expose] public section

/-! The genuine marked pin centre and its finite one-sided debit on
the already registered tape. No new normalization is required. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v exp z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)

local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "Snap" => (T.nativeSnapshot t scale protect)
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Board" => publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin
local notation "Sheet" => T.pressureJobs t scale protect r D₀ b α α1 rate cap thin k u
local notation "Billed" => S.pressureColumns crop X T t scale protect r D₀ α α1 rate cap offer
  cost ready fit Q low tag small
local notation "Pins" => nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer
local notation "Book" => J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap
local notation "Metric" => hubIncidence (rosterHome X.hub)

local notation "Receipt" => S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ


local notation "pins" => J.registeredMarkPinSheet offer D₀ cap tag
local notation "ordinary" => J.ordinaryWitnessSheet T.colors t scale protect
local notation "both" => (pins ++ ordinary)

variable (h G j N j₀ : Nat)
local notation "width" => (2^(G*(v.log2.log2+1)^j):Nat)
local notation "Δ" => (2*(D₀+1))


variable {H j₁ : Nat} {uPin : Rat}
    (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp) Q δ e H j₁ uPin)
    {s : Rat} (M : BulkSelection offer)
    (W : S.MarkedReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit
        Q low tag small k u d δ e ε μ s M)

theorem pin_probe_cost (y x : Fin v) :
    (J.registeredMarkPin offer D₀ cap tag y x).column.cost Stock≤
      (offer.incomingColumn D₀ cap tag y).cost Stock := by
  let P := (J.registeredMarkPin offer D₀ cap tag y x).column
  let Q := offer.incomingColumn D₀ cap tag y
  apply rat_sum_map_le (List.finRange X.hub.length)
  intro i _
  have h := box_abs_le (P.small i)
  change (P.coeff i).abs≤(v:Rat)⁻¹*1 at h
  rw [Rat.mul_one] at h
  have ip := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have hp := Rat.natCast_pos.mpr (offer.active (X.hub.get i) (List.get_mem ..))
  have eq : (Q.coeff i).abs=(v:Rat)⁻¹ := by
    change ((v:Rat)⁻¹*(((X.hub.get i).pins:Rat)*((X.hub.get i).pins:Rat)⁻¹)).abs=_
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hp),Rat.mul_one,Rat.abs_of_nonneg ip]
  let r := BulkWire.allow Stock (BulkWinner.wire (X.hub.get i) y tag)
  change (P.coeff i).abs*((1:Nat):Rat)*(r*1)≤(Q.coeff i).abs*((1:Nat):Rat)*(r*1)
  rw [eq]
  change (P.coeff i).abs*((1:Nat):Rat)*(r*1)≤(v:Rat)⁻¹*((1:Nat):Rat)*(r*1)
  simp only [Rat.natCast_ofNat,Rat.mul_one]
  exact Rat.mul_le_mul_of_nonneg_right h (BulkWire.allow_nonneg _ _)

include I in
theorem marked_goal_bound (y : Fin v) :
    J.pinGoal (TipBook.jMean (S.result crop) C.ρ y)≤J.M*(v:Rat) := by
  rw [J.pin_mark_goal]
  have vp := Rat.natCast_pos.mpr J.v0
  have vi := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  have m0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have m := Rat.mul_nonneg m0 vi
  have L (h : X.HostHub) (_ : h∈X.hub.attach) :
      (Series (J.pinMarkWeight (fun _=>false) y h):Rat)*(C.ρ*J.book.pin.O h.val.site y/(v:Rat)) ≤
        J.M*(v:Rat)⁻¹*(h.val.pins:Rat) := by
    have fh := (J.book.pin.absolute h.val.site y).2
    have op := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left fh C.ρ0)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt protect) m0)
      (show (1:Rat)*J.M≤J.M by rw [Rat.one_mul];exact Rat.le_refl))
    have cp := series_le (J.pinMarkWeight (fun _=>false) y h) (fun _=>1)
      (J.pin_mark_unit (fun _=>false) y h)
    have mx : Series (fun _ : Fin h.val.pins=>1)=h.val.pins := by
      rw [Orientation.series_map,DegreeLedger.sum_map_const,List.length_finRange,Nat.one_mul]
    rw [mx] at cp
    have a := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right op vi)
      (Rat.natCast_nonneg (a:=Series (J.pinMarkWeight (fun _=>false) y h)))
    apply Rat.le_trans a
    rw [Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr cp) m
  apply Rat.le_trans (rat_sum_map_le X.hub.attach _ _ L)
  rw [rat_sum_map_scale,List.attach_map_val (l:=X.hub) (f:=fun a=>(a.pins:Rat))]
  have b := rat_sum_map_le (List.finRange v) (fun y=>(hostPinLoad X.hub y:Rat))
    (fun _=>(v:Rat)) (fun y _=>Rat.natCast_le_natCast.mpr (I.room y))
  rw [rat_sum_const,List.length_finRange] at b
  have f : ((X.hub.map fun h=>(h.pins:Rat)).sum)≤(v:Rat)*(v:Rat) := by
    have n := host_load_total X.hub
    have t := congrArg (fun a:Nat=>(a:Rat)) n
    simp only [cast_sum_nat,List.map_map,Function.comp_def] at t
    rw [←t];exact b
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left f m)
  rw [←Rat.mul_assoc,Rat.mul_assoc J.M,Rat.inv_mul_cancel _ (Rat.ne_of_gt vp),Rat.mul_one]
  exact Rat.le_refl

include low W I in
theorem marked_debit_bound (y x : Fin v) :
    J.markedPinDebit offer D₀ cap tag y x M δ e J.M (J.M*(v:Rat)) ≤ uPin*(v:Rat) := by
  have f0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have p0 : 0<1-C.ρ := by grind only
  have num := offer.incoming_fee_from_calibration (1-C.ρ) C.ζ J.M δ e uPin p0 f0
    C.ζ0 I.z1 I.δs I.e0 I.es scale I.upper I.fee
  obtain ⟨_,rows,fd,rad,wid,os⟩ := X.source_calibration_poly J.book I.Ebound H j₁ I.H0 I.poly
  have geo := X.pin_guard_geometry _ _ rows os
  have large := I.large.guard
  have h0 : 0<6*H := Nat.mul_pos (by decide) I.H0
  have g1 := guard_fee_at_cutoff (6*H) j₁ h0 J.M C.ζ f0 I.z0 D₀ r X.skeletonEdges X.occupied
    J.book.pin.exceptional large ⟨I.degree.symm ▸ fd,I.radius.symm ▸ rad,I.degree.symm ▸ wid,
      geo.1,geo.2⟩ y
  have c1 := Rat.le_trans (S.pin_probe_cost crop X T t scale protect D₀ cap offer tag y x)
    (offer.incoming_cost_from_mass D₀ cap tag y I.room).2
  have q1 := offer.incoming_rounding_from_fibres Q I.room low C.ζ I.bit
  have v0 := Rat.natCast_nonneg (a:=v)
  have p1 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right c1 I.e0) v0
  have f1 := Rat.mul_le_mul_of_nonneg_right num v0
  unfold TipBook.markedPinDebit
  rw [W.base.excess,W.base.radius,W.base.marked,W.base.occupation,W.base.skeleton,I.depth,I.old,I.occupied]
  simp only [Rat.div_def] at g1 q1 f1 ⊢
  grind only

include low W I in
theorem marked_pin_receipt (lo : Rat)
    (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo) (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (y x : Fin v) (away : x≠y) :
    J.pinGoal (TipBook.jMean (S.result crop) C.ρ y)-uPin*(v:Rat) ≤
      (M.namedStock I.mask).fixedDrift (J.pinMarkWeight M.k x) y := by
  have e1 : 1-M.p=C.ρ := by rw [W.slot];grind only
  have f0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have bb := S.marked_goal_bound crop X T t scale protect r D₀ offer Q δ e I y
  have cp := S.marked_debit_bound crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ I M W y x
  have fee : J.pinGoal (TipBook.jMean (S.result crop) (1-M.p) y)≤J.M*(v:Rat) := by rw [e1]; exact bb
  have face (a b) : Box (offer.profile a b) J.M := by rw [I.profile];exact J.book.pin.absolute _ _
  have margin := J.marked_fixed_drift_actual offer D₀ cap tag y x M I.mask
    (W.slot.trans W.edge.symm) (W.base.excess.symm ▸ C.ζ0) away I.profile J.M (J.M*(v:Rat))
    f0 (Rat.mul_nonneg f0 Rat.natCast_nonneg) fee face
    (fun h hm=>Nat.le_trans (S.hub_load_at_site X hm) (I.room h.site)) s lo e δ (Rat.le_of_lt I.δ0)
    s0 s1 lo0 (W.base.depth.symm ▸ lo1) I.e0 gain
    (fun V mem=>W.reads V (List.mem_append_left _ mem))
  rw [e1] at margin
  exact Rat.le_trans (by grind only) margin

end BHPT.AtomPrep.Decomp.Stage
