module
public import BHPT.SolStageTerminalPinCenters
public import BHPT.SolActualWeightedTail
public import BHPT.SolStageTerminalSurvival
public import BHPT.SolInvoiceRowRoom
public import BHPT.SolSettledWeightedPrint
public import BHPT.SolSettledWeightedOrdinary
public import BHPT.SolSettledOrdinaryRows
public import BHPT.SolStageTerminalMatching
public import BHPT.SolTerminalMeasuredClose
public import BHPT.SolFarPinCenters
public import BHPT.SolOrdinaryWeightedPaintCost
public import BHPT.SolSettledActualTail
public import BHPT.PhysicalMarkedPin
public import BHPT.SolFreshTerminalKeep

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {g K w l n : Nat} {F : Family g}
    (S : Stage F K w l (hostOrder n)) (crop : S.Crops) (X : S.uncut.Scaffold (hostOrder n))
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank (hostOrder n) g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : ((hostOrder n):Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w (hostOrder n) L) (ready : S.uncut.Ready L' w (hostOrder n) (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,(hostOrder n)≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin (hostOrder n)) (d : Nat) (δ e ε μ : Rat)


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)
  {H₀ j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp+5) Q δ e H₀ j₁ uPin)
  {H j Ld c₀ pair : Nat} {bill err : Rat}
  (P : S.PressureScale crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err)

local notation "load" => thinLoad (hostOrder n) Ld
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Stock" => (T.colors.bulkPaint t scale protect)
variable (tests : BulkSeed.Tests R (hostOrder n))



open SmallMenu PinSample
variable (ξ : Nat)
local notation "p₀" => (2*Chart^4/((hostOrder n):Rat))
local notation "guest" => skeletonPerGuest (hostOrder n) w K
local notation "oldWidth" => (X.columnCap*guest:Nat)
local notation "edge" => (oldWidth+1)
local notation "slot" => (guest+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "rail" => railWidth (hostOrder n) w K l r D₀ pair load load
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r):Nat)
local notation "tollV" => signedToll (hostOrder n) rail slot edge D₀ b r Chart α δ e p₀ z bill err


local notation "collect" => captureCost (hostOrder n) shadow ξ X.columnCap

local notation "st" => BulkGauge.state Stock M.d M.k M.ω
local notation "W" => M.namedStock I.mask

variable {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (degreeCap : Nat) (amp gain : Nat) (gain0 : 0<gain) (bound : α≤(amp:Rat))
    (size : 3*gain*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤(hostOrder n))
    (G₀ j₂ h n' ℓ : Nat) (μ' η : Rat) (meterSize : (K+1:Nat)≤μ') (η0 : 0<η)
    (large : bulkPaidCutoff K 5 4 G₀ j₂ α C.jointFloor ε μ μ' η≤(hostOrder n))
    (sizes : BulkSizes (hostOrder n) G₀ j₂ D₀ (b+2*(D₀+1)^r) r n' ℓ)
    (v4 : 4≤(hostOrder n)) (sparse : pair*(hostOrder n).log2^3≤(hostOrder n)) (nonhub : (S.result crop).NonhubCap pair)
    (sat : totalEdges F=hostBudget n)
    (fee : Rat)
    (testsOK : ∀ y,J.terminalCensus C M.k y ⊆ tests y)


local notation "raw" => rawTerminalSlots Stock st M.σ 1
local notation "geo" => rawTerminalGraph Stock st M.σ 1
local notation "far" => terminalFar X.hub (h+h)
local notation "farCost" => ((((D₀+1)^(h+h):Nat)):Rat)
local notation "aStar" => TipPlan.floor a C.δ C.κ J.M
local notation "κStar" => C.κ/20
local notation "capM" => terminalCoefficientCap aStar
local notation "norm" => (TipBook.markedSlotNormalizer C:Rat)
local notation "clipBill" => (2*(C.κ/20)⁻¹)*((hostOrder n):Rat)⁻¹
local notation "rowFe" => roleError K α C.jointFloor δ e ε μ
local notation "ticket" => C.jointFloor⁻¹*(C.jointFloor⁻¹*α)
local notation "surcharge" => BulkDemand.publicCap K α C.jointFloor δ e μ+ticket
local notation "bias" => 2*C.ε*C.stock⁻¹

variable {s : Rat} (MR : S.MarkedReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ s M)
  (lo : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
  (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (gains : 1-e≤((2^t:Nat):Rat)*lo^t)
  (qd qs : TailScale) (stepD : qd.scale*4≤1/2) (stepS : qs.scale*4≤1/2)
  (burnD : 32*qd.scale*qd.scale*(X.hub.length:Rat)≤1/2)
  (burnS : 32*qs.scale*qs.scale*((hostOrder n):Rat)≤1/2)

private theorem ratSelf (p : Rat) : p≤p := Rat.le_refl

private theorem measuredMassPos {m : Rat} (q : 1≤m) : 0<m := by grind

set_option maxHeartbeats 1200000
set_option Elab.async false
set_option maxRecDepth 600
set_option linter.unusedVariables false in
include P amp gain gain0 bound size meterSize η0 large sizes v4 sparse nonhub sat testsOK
  MR s0 s1 lo0 lo1 gains in
theorem terminal_from_primary (radius : h+h≤r)
    (enough : BulkBoard.residualFee g (hostOrder n) w J.a D₀ (X.columnCap*skeletonPerGuest (hostOrder n) w K) (thinLoad (hostOrder n) Ld)
      (captureCost (hostOrder n) ((D₀+1)^r+(b+2*(D₀+1)^r)) ξ X.columnCap) gain α δ e η fee uPin C≤(degreeCap:Rat)) 
    (extra : List (PinSample.Alarm (M.namedStock I.mask).stock))
    (prim : S.PrimarySettlement crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair)
        (bill:=bill) (err:=err) tests extra ξ fee)
    (extraOK : T.weightedPinAlarms a0 a1 raw W geo qd qs stepD stepS burnD burnS ⊆ extra)
    (fieldOK : ∀ y,T.weightedTerminalCensus a0 a1 raw geo y ⊆ tests y)
    (pinPaint : ∀ Y∈T.weightedPinPaintMenu a a0 a1 tag D₀ cap offer.unique h,
      Y.Read Stock M.d M.k M.ω M.σ δ e)
    (dirPaint : ∀ Y∈T.weightedDirectionMenu t scale protect a0 a1 h,
      Y.Read Stock M.d M.k M.ω M.σ δ e)
    (slotPaint : ∀ Y∈T.weightedSlotMenu t scale protect a0 a1 h,
      Y.Read Stock M.d M.k M.ω M.σ δ e)
    (tailPaint : ∀ Y∈(J.plan.pre T.colors (fun _=>true)).tailMenu capM (T.boxed a0 a1) J.v0 (rosterHome X.hub) h,
      Box (scoreOf (Y.late Stock M.d M.k M.ω) M.σ-Y.Estimate Stock) (3*δ+Y.cost Stock*e))
    (toll0 : 0≤tollV)
    (ζsmall : C.ζ≤1/2)
    (d₀ s₀ E₀ E₁ τ₁ tollD tollS : Rat)
    (invoiceD : 6*rowFe+2*C.jointFloor⁻¹*tollV+2*surcharge/(w:Rat)+ticket*((2*collect:Nat):Rat)/(((hostOrder n):Rat)*((hostOrder n):Rat))≤tollD)
    (invoiceS : 3*rowFe+C.jointFloor⁻¹*tollV+surcharge/(w:Rat)+9*ticket*(shadow:Rat)/((hostOrder n):Rat)≤tollS)
    (clip0 : 0<τ₁) (clipSize : TipBook.markedClipCutoff X.bound.fixedDegree r X.columnCap (C.κ/20) τ₁≤(hostOrder n))
    (ordDroom : η+(3*δ+2*norm*e+(((X.bound.fixedDegree+1)^r+X.columnCap:Nat):Rat)*clipBill)+tollD≤d₀)
    (ordSroom : η+(3*δ+2*norm*e+(2*bias+2*((hostOrder n):Rat)⁻¹)+(shadow:Rat)*clipBill)+tollS≤s₀)
    (ordJroom : η+(3*δ+norm*e)+τ₁+tollD≤E₁)
    (pinDroom : ∀ y,qd.error+ (2*C.ζ*(g:Rat)+((hostOrder n):Rat)*(3*δ+(2*(Stock).bank.scale*offer.upper)*e+
          (X.hub.length:Rat)*((hostOrder n):Rat)⁻¹*(1/((2^t:Nat):Rat)))+
          BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ J.M y)≤d₀*((hostOrder n):Rat))
    (pinSroom : ∀ i,qs.error+(4*C.ζ*((hostOrder n):Rat)+((hostOrder n):Rat)*(3*δ+(2*(Stock).bank.scale*offer.upper)*e+
          ((TipBook.Tape.slotPinHubs X i).length:Rat)*(1/((2^t:Nat):Rat)))+
          J.M*(bias*((hostOrder n):Rat)+1+(M.guardCap D₀ oldWidth guest:Rat)))≤s₀*((hostOrder n):Rat))
    (sumD : (X.columnCap:Rat)+2*d₀*((hostOrder n):Rat)≤E₀*((hostOrder n):Rat))
    (sumS : ((degreeCap+2*oldWidth:Nat):Rat)+2*s₀*((hostOrder n):Rat)≤E₀*((hostOrder n):Rat))
    (sumT : ((3*δ+2*e+(bias+((hostOrder n):Rat)⁻¹))*((hostOrder n):Rat)+((degreeCap+2*oldWidth+guest:Nat):Rat))≤E₀*((hostOrder n):Rat))
    (sumJ : aStar*((hostOrder n):Rat)+farCost+(X.columnCap:Rat)+(uPin*((hostOrder n):Rat)+uPin*((hostOrder n):Rat)+1)+E₁*((hostOrder n):Rat)≤
      C.leaf*J.b*C.ρ/3*((hostOrder n):Rat))
    (εf τf : Rat)
    (largeF : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (measuredMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      (Leaf.terminalSchedule aStar κStar c0 c1 κ0).cutoff≤(hostOrder n))
    (clipF : δ≤C.ρ^3/8) (lowerF : aStar≤C.ρ^3/4) (εf0 : 0≤εf) (τf0 : 0≤τf)
    (εfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (measuredMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      εf≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).epsilon)
    (τfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (measuredMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      τf≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).near)
    (dirty : farCost≤τf*((hostOrder n):Rat))
    (edgeDamage : (2:Rat)*(oldWidth:Rat)≤C.ρ^3/8*((hostOrder n):Rat))
    (bothDamage : (oldWidth:Rat)+2*((guest+(D₀+1)^(h+h):Nat):Rat)≤C.ρ^3/8*((hostOrder n):Rat))
    (final : E₀*((hostOrder n):Rat)+farCost≤εf*((hostOrder n):Rat)) (finalLe : E₀≤εf) :
    Nonempty (Packing n F) := by
  classical
  obtain ⟨q,paid,passed,inc,extras,marker,ids,run,rule,Y,hist,hit,away,home,rad,short,census,capture,source,color,admit,slots,edges⟩ := prim
  let alloc := (W).allocation paid
  let empty := S.fresh_empty crop X alloc pair load
  let G := provisionalPressureBoard T t scale protect r run hit empty away home rad
    cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
  let I₁ := settledInstalled run hit
  obtain ⟨H₁,matching,weighted,marked,degCap⟩ := S.primary_paid_terminal crop X T t scale protect r D₀ b α α1 rate cap thin
    offer cost ready fit Q low tag small k u d δ e ε μ M U I P tests ξ a0 a1 degreeCap
    amp gain gain0 bound size G₀ j₂ n' ℓ μ' η meterSize η0 large sizes v4 sparse nonhub sat fee testsOK
    paid inc run hit away home rad short enough census capture source color admit slots edges
  let Pay := matching.paid
  have terminal (p : NativePort (hostOrder n) g) : ((Stock).stock p).terminal=1 := rfl
  have bits (p : NativePort (hostOrder n) g) : (st p).protectedBit= !((W).keep p) := rfl
  have keep := S.reached_old crop X T t scale protect M I.mask paid run hit
  have same : ∀ i,∀ u∈(S.uncut i).old,I₁.label i u=X.oldLabel alloc i u := keep
  have surv := S.settled_terminal_survive crop X T t scale protect M I.mask paid run hit
    rule away home rad ids matching
  have sym := native_ideal_symm J.book T.colors T.stock_exact
  have Dprice (y z : Fin (hostOrder n)) (f : far (y,z)=true) :
      ¬Within (hubIncidence (rosterHome X.hub)) (h+h) (.inl y) (.inl z) := by simpa only [terminalFar,decide_eq_true_eq] using f
  have pinERR := S.terminal_pin_centers crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I a0 a1 h ζsmall pinPaint
  have Hp (y z : Fin (hostOrder n)) (f : far (y,z)=true) := pinERR.1 y z (Dprice y z f)
  let weightedOrd : ∀ V∈T.weightedTerminalSurveys a0 a1 raw geo,∀ p z : Rat,
      Box (V.forecast G J.route-V.paper G J.route) (((hostOrder n:Rat)*(hostOrder n:Rat))*p) →
      V.invoice G J.route tollV≤z*((hostOrder n:Rat)*(hostOrder n:Rat)) →
      Box (J.route.matched R I₁ Pay V.q-J.atomGoal V.f) ((η+p+z)*(hostOrder n:Rat)) :=
    fun V hv p z f bill=>settled_weighted_ordinary T t scale protect r run hit empty away home rad
      cost D₀ b α α1 rate cap thin M.d M.k M.ω M.σ δ e ε μ U.window
      a0 a1 (η:=η) (err:=tollV) (toll:=z) Pay (fun a=>admit a false) weighted
      (fun i y f ok m=>census i y f ok (fieldOK y m)) V hv p f bill
  have w0 : 0<w := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0<8) (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le (Nat.succ_pos _) P.width)) P.rich
  have Gthin : G.Sparse := fun x=>Nat.le_trans (thin x) (Nat.le_add_right _ _)
  have oD (y z : Fin (hostOrder n)) (ff : far (y,z)=true) :
      Box (J.route.matched R I₁ Pay (T.dTask a raw y z)-J.atomGoal (T.dMean a y z)) (d₀*(hostOrder n:Rat)) := by
    let V := Survey.direction T a0 a1 raw y z
    have m := T.weighted_direction_survey_mem a0 a1 raw geo y z
    have f := Dprice y z ff
    have p := settled_weighted_direction_print T t scale protect r run hit empty away home rad cost D₀ b α α1
      rate cap thin M.d M.k M.ω M.σ δ e ε μ U.window a0 a1 y z
      (dirPaint _ (T.weighted_direction_mem t scale protect a0 a1 h y z f))
    have w := V.invoice_column_room G J.route y rfl tollV tollD toll0 w0 J.v0 ready.few cost Gthin J.same capture invoiceD
    have forecast := Rat.mul_le_mul_of_nonneg_right
      (T.weighted_direction_report_cost t scale protect a0 a1 h ready.few y z f) I.e0
    have fee := rat_add_le (rat_add_le (ratSelf η)
      (rat_add_le (rat_add_le (ratSelf (3*δ)) forecast) (ratSelf
        ((((X.bound.fixedDegree+1)^r+X.columnCap:Nat):Rat)*clipBill)))) (ratSelf tollD)
    exact (weightedOrd V m _ tollD p (by simpa only [Rat.mul_assoc] using w)).weaken
      (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans fee ordDroom) Rat.natCast_nonneg)
  have oS (i : Fin g) (z : Fin (hostOrder n))
      (away₁ : ¬Within (hubIncidence (rosterHome X.hub)) (h+h) (.inr i) (.inl z)) :
      Box (J.route.matched R I₁ Pay (T.sTask a geo i z)-J.atomGoal (T.sMean a i z)) (s₀*(hostOrder n:Rat)) := by
    let V := Survey.slot T a0 a1 geo i z
    have m := T.weighted_slot_survey_mem a0 a1 raw geo i z
    have p := settled_weighted_slot_print T t scale protect r run hit empty away home rad cost D₀ b α α1
      rate cap thin M.d M.k M.ω M.σ δ e ε μ U.window a0 a1 i z sym
      (slotPaint _ (T.weighted_slot_mem t scale protect a0 a1 h i z away₁))
    have w := V.invoice_row_room G J.route i rfl tollV tollS w0 J.v0 cost Gthin (ready.fits i) invoiceS
    have forecast := Rat.mul_le_mul_of_nonneg_right
      (T.weighted_slot_report_cost t scale protect a0 a1 h i z away₁) I.e0
    have scal := rat_add_le (rat_add_le (rat_add_le (ratSelf (3*δ)) forecast)
      (ratSelf (2*bias+2*(hostOrder n:Rat)⁻¹))) (ratSelf ((shadow:Rat)*clipBill))
    exact (weightedOrd V m _ tollS p w).weaken
      (Rat.mul_le_mul_of_nonneg_right
        (Rat.le_trans (rat_add_le (rat_add_le (ratSelf η) scal) (ratSelf tollS)) ordSroom) Rat.natCast_nonneg)
  have oJ (y z : Fin (hostOrder n)) (ne : z≠y) :
      let V := TipBook.protectedSurvey (D:=S.result crop) M.k y z (fun _=>1)
        (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
      Box (J.route.matched R I₁ Pay V.q-J.atomGoal V.f) (E₁*(hostOrder n:Rat)) := by
    intro V
    have seen₁ Y (read : Y∈J.ordinaryWitnessSheet T.colors t scale protect) :=
      MR.reads Y (List.mem_append_right _ read)
    have rawJ := settled_all_marked_ordinary T t scale protect r run hit empty away home rad cost D₀ b α α1
      rate cap thin M.d M.k M.ω M.σ δ e ε μ U.window (η:=η) (err:=tollV) (τ:=τ₁) (pay:=tollD) Pay
      s lo s0 s1 lo0 (U.depth.symm ▸ lo1) I.e0 gains w0 toll0 clip0 ready.few seen₁ (fun a=>admit a false)
      marked (fun i y f ok m=>census i y f ok (testsOK y (J.terminal_census_marks C M.k y m)))
      collect capture invoiceD clipSize y z ne
    have b := J.witness_merge_fee T.colors t scale protect M.k y z ne ready.few I.e0
    exact rawJ.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (rat_add_le (rat_add_le (rat_add_le (ratSelf η)
      (rat_add_le (ratSelf (3*δ)) b)) (ratSelf τ₁)) (ratSelf tollD)) ordJroom) Rat.natCast_nonneg)
  have Jpin := S.marked_pin_receipt crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit
      Q low tag small k u d δ e ε μ I M MR lo s0 s1 lo0 lo1 gains
  have parent := settled_actual_parent_far T t scale protect r run hit empty away home rad st M.σ matching alloc same
    h radius radius
  have trow := T.actual_weighted_tail a0 a1 I₁ (R.pay Pay) t scale protect M.d M.k M.ω M.σ
    h far δ e I.e0 sym parent tailPaint surv.val degreeCap oldWidth guest degCap
    (fun y=>by rw [surv.property.1];exact X.physical_skeleton_degree _ S.uncut_skeleton_small y)
    (fun i=>by rw [surv.property.2,Scaffold.occupied,List.length_map];exact S.uncut_skeleton_small i)
  have pr : 0<C.ρ := by
    rcases Rat.le_iff_lt_or_eq.mp C.ρ0 with h0|eq
    · exact h0
    have z : aStar≤0 := by
      simpa only [← eq, (show (0:Rat)^3/4=0 by decide +kernel)] using lowerF
    exact False.elim ((Rat.not_lt.mpr z) (TipPlan.floor_pos a0 C.δ0 C.κ0 (measuredMassPos J.m1)))
  exact T.finish_measured_terminal I₁ Pay (W) paid (Stock) st M.σ (h+h) a0 a1
    qd qs stepD stepS burnD burnS sat ready.few v4 D₀ guest cap S.uncut_skeleton_small δ εf τf
    largeF clipF lowerF pr (Rat.le_of_lt protect) εf0 τf0 εfRoom τfRoom dirty MR.stock bits terminal
    surv.val surv.property.1 surv.property.2 edgeDamage bothDamage degreeCap degCap same
    (fun a m=>extras a (extraOK m)) d₀ s₀ E₀ _ _ Hp (fun i z p=>pinERR.2 i z p) oD oS
    (fun y z _=>pinDroom y) (fun i z _=>pinSroom i) sumD sumS final finalLe
    (fun u=>(trow u).weaken sumT) uPin E₁ marker Jpin oJ sumJ

#print axioms terminal_from_primary

end BHPT.AtomPrep.Decomp.Stage
