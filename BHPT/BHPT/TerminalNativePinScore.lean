module
public import BHPT.TerminalNativePaidSlot
public import BHPT.TerminalPinLowerChoice
public import BHPT.AtomDecompACtests

@[expose] public section

/-! # Old paid-pin scores on the original draw.
The cards are functions of the completed colour tape and original job laws,
not of any paid pin, active anchor label, or continuation chosen later.
-/

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinSample PinSample.Meter TerminalMoments
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

noncomputable def incomingSignal (y : Fin v) (cap : Nat) (L : List (List B.Copy)) : Bool :=
  decide (PinSample.fibreSum ((B.fixedScores (fun _ _=>1) y).map Prod.snd) L<cap)

noncomputable def incomingWatchAtMargin (y : Fin v) (cap D bits : Nat)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (ε : Rat) (e0 : 0<ε)
    (gap : 0<cap→(cap:Rat)+ε*(v:Rat)≤B.fixedDrift (fun _ _=>1) y)
    (large : ((PinSample.retentionScale (2*(D+1)) ε*bits:Nat):Rat)≤ε*(v:Rat)/2) :
    Alarm B.stock where
  signal := B.incomingSignal y cap
  cost := ((2:Rat)^bits)⁻¹
  rare := by
    by_cases pos : 0<cap
    · let K := PinSample.retentionScale (2*(D+1)) ε
      let q := PinSample.lowerBase K K
      have K0 := PinSample.retention_scale_pos (2*(D+1)) ε
      have q0 : 0<q := PinSample.lower_base_pos K K K0 K0
      have q1 : q≤1 := PinSample.lower_base_le_one K K K0 K0
      have order : H.length≤2*(D+1)*v := by
        apply Nat.le_trans (bulk_roster_length H B.unique D degree)
        rw [Nat.mul_assoc,Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ hosts
      have budget :
          ((B.fixedScores (fun _ _=>1) y).map (fun f=>1+(q-1)*f.mean)).prod≤
          q^cap*((2:Rat)^bits)⁻¹ := by
        apply PinSample.retention_budget_at_margin (B.fixedScores (fun _ _=>1) y) (2*(D+1)) v cap bits ε e0
        · simpa only [fixedScores,List.length_map,List.length_attach] using order
        · exact B.fixed_unit_is_binary y
        · rw [B.fixed_drift]
          exact gap pos
        · exact large
      exact Rat.le_of_mul_le_mul_left
        (Rat.le_trans (B.incoming_lower_event y cap q0 q1) budget) (Rat.pow_pos q0)
    · have z : cap=0 := by omega
      simp only [incomingSignal,z,Nat.not_lt_zero,decide_false,indicator,Bool.false_eq_true,ite_false,PinSample.joint_const]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))

theorem incomingWatch_pass (y : Fin v) (cap D bits : Nat)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (ε : Rat) (e0 : 0<ε)
    (gap : 0<cap→(cap:Rat)+ε*(v:Rat)≤B.fixedDrift (fun _ _=>1) y)
    (large : ((PinSample.retentionScale (2*(D+1)) ε*bits:Nat):Rat)≤ε*(v:Rat)/2)
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (pass : (B.incomingWatchAtMargin y cap D bits hosts degree ε e0 gap large).signal L=false) :
    cap≤(B.allocation paid).incomingDegree y := by
  rw [←B.unit_score_is_incoming paid]
  exact Nat.le_of_not_gt (of_decide_eq_false pass)

end BHPT.AtomPrep.PinMerge.FrozenHubCopies

namespace BHPT.AtomPrep.PinMerge.BulkSeed
open Coins Nibble PinSample PinSample.Meter AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (S : BulkSeed R v c) (A : U.Scaffold v)
    {Z : List (Fin v)} {r : Nat} (B : FrozenHubCopies A.hub (A.actualPinPool Z r))

/-- One draw of the actual ordered paid copies clears the incoming physical
floor and all label-free signed slot/edge source cards. Existing companion
tests participate at their exact charges; nothing is resampled after seeing
a future anchor history. -/
theorem take_all_with_incoming (V : Tests R v) {L : Fin g→Nat} {z C : Rat} {d : Nat}
    (ready : U.Ready L w v (d+5) z C) (v2 : 2≤v)
    (width : ∀ y,(V y).length≤v^d) (z0 : 0<z)
    (cap : Fin v→Nat) (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (ε : Rat) (e0 : 0<ε)
    (gap : ∀ y,0<cap y→(cap y:Rat)+ε*(v:Rat)≤B.fixedDrift (fun _ _=>1) y)
    (large : ((PinSample.retentionScale (2*(D₀+1)) ε*dyadicOrder v (d+5):Nat):Rat)≤ε*(v:Rat)/2)
    (other : List (Alarm B.stock)) (room : (other.map Alarm.cost).sum<3/4) :
    ∃ J,∃ paid : Joint B.stock J,
      S.Passed A B V v z C paid ∧
      (∀ y,cap y≤(B.allocation paid).incomingDegree y) ∧
      (∀ a∈other,a.signal J=false) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName k) := by
  let bits := dyadicOrder v (d+5)
  let E (y : Fin v) := B.incomingWatchAtMargin y (cap y) D₀ bits ready.few degree ε e0 (gap y) large
  let menu := (List.finRange v).map E
  have q : v≤v^(d+5) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right ready.pos (show 1≤d+5 by omega)
  have a := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.mul_le_mul_left 32 q)
    (poly_cover ready.log_min (d+5)))
  rw [Rat.natCast_mul,Rat.natCast_pow] at a
  have h : (menu.map Alarm.cost).sum≤1/32 := by
    let z := (2:Rat)^bits
    have z0 : 0<z := Rat.pow_pos (by decide)
    dsimp only [menu]
    rw [List.map_map]
    change ((List.finRange v).map (fun _ => z⁻¹)).sum≤1/32
    rw [rat_sum_const,List.length_finRange]
    apply Rat.le_of_mul_le_mul_right _ z0
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt z0),Rat.mul_one]
    change 32*(v:Rat)≤z at a
    grind
  have merged : (((menu++other).map Alarm.cost).sum)<7/8 := by
    rw [List.map_append,List.sum_append]
    grind
  obtain ⟨J,paid,obs,pass⟩ := S.take_all A B V ready v2 (Nat.le_refl v) width z0 _ merged
  exact ⟨J,paid,obs,fun y=>B.incomingWatch_pass y (cap y) _ _ ready.few degree ε e0 (gap y)
    large paid (pass (E y) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange y)))),
    fun a ma => pass a (List.mem_append_right _ ma),B.allocated_provenance paid⟩

end BHPT.AtomPrep.PinMerge.BulkSeed

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

/-- Sampled solid-colour tape, but no installed labels. -/
noncomputable def nativePinSeed (st : BulkStatus v g) (σ : BulkTape v g 5) : BulkSeed R v 5 :=
  ⟨T.colors.bulkPaint t scale protect,SColorScale.ink,st,σ,X.hub,r,
    X.scaffoldPalette,J.seat.p,J.seat.law,J.seat.trials⟩

private theorem seed_named_law (a : Fin D.jobs.length) :
    (provisionalCell T t scale protect r run reach empty gfar home rad a).source=J.seat.law a := by
  let u := settledKey (J:=J) r run reach empty gfar home rad a false
  let L := boardLocal T t scale protect X.scaffoldPalette r u.val u.property
  have aux (S : AtomTemplate v g) (eq : boardShape (J:=J) u.val=S) :
      ((congrArg (fun S => BulkLocal S (T.colors.bulkPaint t scale protect) SColorScale.ink
        (rosterHome X.hub) r J.seat.p C.jointFloor) eq).mp L).source = L.source := by
    subst S; rfl
  exact aux _ (board_shape_recovers (J:=J) P.cur.label a false (fun _ _=>true) (fun _=>true))

private theorem same_seed {paint : BulkPaint v g 5} {ink : BulkInk 5}
    {st : BulkStatus v g} {σ : BulkTape v g 5} {hubs : List (HubPlacement v g)}
    {reach : Nat} {sparse : SparsePalette v g} {p : Rat}
    {law law' : Fin D.jobs.length→EdgeLaw v} (eq : law=law')
    (r : ∀ a,TrialBounds (law a) p) (s : ∀ a,TrialBounds (law' a) p) :
    (⟨paint,ink,st,σ,hubs,reach,sparse,p,law,r⟩ : BulkSeed R v 5)=
      ⟨paint,ink,st,σ,hubs,reach,sparse,p,law',s⟩ := by
  subst law'
  have u : r=s := funext (fun a=>by cases r a; cases s a; rfl)
  rw [u]

/-- Full static rows (not just their means) agree on every possible
bank outcome of this colour tape and every reached continuation. -/
theorem settled_pinSeed_eq {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ) :
    (provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win).seed =
        nativePinSeed T t scale protect r st σ :=
  same_seed (funext (seed_named_law T t scale protect r run reach empty gfar home rad)) _ _

/-- For the actual reached slot report, the preinstalled test is the
exact centred signed pin charge, including surplus selected copies. -/
theorem settled_pin_slot_read {L L' : Fin g→Nat} (cost : D.Costed w v L)
    (sound : ∀ i,(U i).Sound) (crop : D.Recrop U)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)
    {Y : List (Fin v)} {u k : Nat} {z capPrice : Rat}
    (stock : FrozenHubCopies X.hub (X.actualPinPool Y u))
    (ready : U.Ready L' w v k z capPrice)
    (V : BulkSeed.Tests R v) {q : List (List stock.Copy)} (paid : Joint stock.stock q)
    (passed : (nativePinSeed T t scale protect r st σ).Passed X stock V v z capPrice paid)
    (fees : C.jointFloor⁻¹*α≤capPrice) (i : Fin g) (y : Fin v)
    (plain : (fun _ _=>1)∈V y) :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    Box (H.pinDeviation X stock paid v (H.census i y _ H.plain_coeffs)) z := by
  intro H
  have eq : H.seed=nativePinSeed T t scale protect r st σ :=
    settled_pinSeed_eq T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  have h : H.seed.Passed X stock V v z capPrice paid := (congrArg (fun S : BulkSeed R v 5 => S.Passed X stock V v z capPrice paid) eq).mpr passed
  exact H.slot_review X stock sound crop (by rfl) ready cost paid h i y H.plain_coeffs plain fees

end BHPT.AtomPrep.AtomDecomposition.Expansion
