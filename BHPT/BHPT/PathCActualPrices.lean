module
public import BHPT.PathDReceiptPrices
public import BHPT.PathEFixedScale

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel
variable {c d k b n m t : Nat} (U : Orders c d k)

/-- Spread, pool, and physical prices use one realized raw D
Bernoulli draw. The remaining assumptions are pre-draw scalar
inequalities and the E normalization bounds, not paid observations. -/
theorem finite_afterC_rates_with_centers (large : U.threshold≤b)
    (X : ETicks) (Q : GuestScale) (scatter : Nat)
    {uE uF z ξ ξD ξL μ pool E uFinal : Rat} {jobs : Nat}
    (s : EScale b (U.middle b) (U.pending b) n m t := U.eFixed large uE X Q scatter)
    (sEQ : s=U.eFixed large uE X Q scatter := by rfl)
    (ok : s.Permitted)
    (μ0 : 0<μ) (smallμ : 8*μ*((U.u:Rat)*(U.u:Rat))≤1)
    (r0 : 0≤cArmRadius b ξ z)
    (rBound : cArmRadius b ξ z≤(μ/8)*(b:Rat))
    (bCut : Arm.Nominal.drawCutoff μ≤b)
    (dCut : U.dCanonicalCutoff X.ΔD≤hostOrder b) (ΔD0 : 0<X.ΔD)
    (mCap : m≤2*hostOrder b)
    (pool0 : 0≤pool) (pool16 : pool≤1/16) (e0 : 0≤X.edge) (e16 : X.edge≤1/16)
    (draw : Arm.Draw b (U.middle b) (U.pending b) (U.armNominal large).prior
        ((U.armNominal large).bumped μ) (cArmRadius b ξ z) :=
      U.dCanonicalDraw large μ0 r0 smallμ rBound bCut)
    (pay : (U.armNominal large).RealPrices μ (cArmRadius b ξ z) draw pool X.edge)
    (accuracy : s.Accuracy (U.errors b) uFinal (tolerance b U.K))
    (edge : (b:Rat)*(8*X.edge)+(U.armNominal large).rowTicket μ (cArmRadius b ξ z) draw.rowDebt≤s.z-s.ΔD*(hostOrder b:Rat))
    (slot : (U.middle b:Rat)*(4*X.edge)+
        (U.armNominal large).colTicket μ (cArmRadius b ξ z) draw.colDebt ≤
      uFinal-s.ΔD*(hostOrder b:Rat))
    (transport : TransportPrices (cOccurrence b) ξ z E) (Esize : ESizeSlack s E)
    (Fsize : LongSlack b (U.long b) U.h U.l U.freeFloor (U.physicalDensity b) s.α s.τ s.Δ s.ΔD (70*E))
    (j2Pos : 1+cOccurrence b<jobs) (jobsQ : s.Q.jobs=(jobs:Rat))
    (uFloor : U.freeFloor≤uF)
    (ξ0 : 0≤ξ) (z0 : 0≤z)
    (graphFee : ξD≤ξ) (rowFee : ((11+6*cOccurrence b:Nat):Rat)+ξD≤ξ)
    (guestFee : ((8*(2*cOccurrence b):Nat):Rat)+ξD≤ξ)
    (nearFee : ((2*(1+cOccurrence b):Nat):Rat)+ξD≤ξ)
    (pinFee : ((2*cOccurrence b+2*(2*cOccurrence b):Nat):Rat)+ξD≤ξ)
    (star : z+(ξL+((2*CPrecharge.oddRadius (hostOrder b):Nat):Rat))/2≤s.jerr)
    (diag : (b:Rat)*(z+(ξL+((2*CPrecharge.oddRadius (hostOrder b):Nat):Rat))/2)≤s.ε) :
    ∃ r : AfterCRates U s z ξ ξD ξL jobs uE uF,
      r.F=(U.armNominal large).prior ∧ r.center=(U.armNominal large).endCenter := by
  subst s
  let s : EScale b (U.middle b) (U.pending b) n m t := U.eFixed large uE X Q scatter
  let M := U.armNominal large
  let r := cArmRadius b ξ z
  let v := M.rowTicket μ r draw.rowDebt
  let T := M.colTicket μ r draw.colDebt
  have DC := U.d_receipt_prices large (Rat.le_of_lt μ0) r0 smallμ pool0 pool16
    (Rat.le_trans e16 (by decide +kernel)) draw pay
  have p := U.path_density_unit large
  have a0 : 0≤s.α := by
    change 0≤1-M.edgeCharge-X.edge
    have q := (U.arm_survival_unit large).1.1
    change 999/1000≤1-M.edgeCharge at q
    simp only [Rat.div_def] at *
    grind only
  have b0 : 0≤s.β := by
    change 0≤1-M.edgeCharge+X.edge
    have q := (U.arm_survival_unit large).1.1
    change 999/1000≤1-M.edgeCharge at q
    simp only [Rat.div_def] at *
    grind only
  have c0 : 0≤T := by
    unfold T Arm.Nominal.colTicket
    have d := draw.colDebt0
    have z := Rat.mul_nonneg (Rat.natCast_nonneg (a:=M.j))
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤4) (Rat.le_of_lt μ0))
    grind only
  have row0 : 0≤v := by
    unfold v Arm.Nominal.rowTicket
    have f := draw.rowDebt0
    have p0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=M.b)) (Rat.le_of_lt μ0)
    grind only
  let W := U.measuredWidth large s (u:=uFinal) (err:=X.edge) (graph:=v) (sl:=T)
    rfl rfl e0 row0 c0 a0 b0
    (by change 1-M.edgeCharge-X.edge+X.edge≤1-M.edgeCharge; grind only)
    Rat.le_refl edge slot
  obtain ⟨L,Lw,Ll,Lh,Lr⟩ := U.arm_fixed_budget large dCut mCap (Rat.le_trans pool16 (by decide +kernel))
    (Rat.le_trans e16 (by decide +kernel)) ΔD0
  let ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial W.ρ W.κ W.e s.ΔD := L
  refine ⟨⟨uFinal,M.vacancy,M.anchor,M.pinTicket μ r draw.colDebt,M.hits,M.hitTicket μ r draw.rowDebt,
    M.poolTicket μ r draw.rowDebt,M.prior,M.bumped μ,μ,M.endCenter,E,U.freeFloor,U.physicalDensity b,
    ok,accuracy,W,ledger,draw,?_,?_,rfl,rfl,?_,?_,transport,Esize,Fsize,j2Pos,jobsQ,?_,uFloor,?_,
    ξ0,z0,?_,graphFee,rowFee,guestFee,nearFee,pinFee,star,diag⟩,rfl,rfl⟩
  · change Arm.Margins _ _ _ M.before M.prior (M.bumped μ) μ r M.endCenter M.density L.w v T _ _ _ _ _
      draw.rowDebt draw.colDebt
    rw [Lw]
    exact DC.1
  · change Arm.Margin L.w M.density L.l L.h _
    rw [Lw,Ll,Lh]
    exact DC.2.2
  · change Arm.Fit _ _ ledger.w s.initial ledger.l ledger.h (1-M.edgeCharge)
      (1-M.slotCharge) X.edge M.vacancy M.terminal T M.anchor _ M.hits _
    change Arm.Fit _ _ L.w M.density L.l L.h (1-M.edgeCharge)
      (1-M.slotCharge) X.edge M.vacancy M.terminal T M.anchor _ M.hits _
    rw [Lw,Ll,Lh]
    exact DC.2.1
  · rw [show ledger.r=1 from Lr,Nat.mul_one]
    exact U.middle_sparse large
  · rfl
  · exact Rat.le_refl
  · exact ⟨Rat.le_of_lt p.1,p.2⟩


theorem finite_afterC_rates (large : U.threshold≤b)
    (X : ETicks) (Q : GuestScale) (scatter : Nat)
    {uE uF z ξ ξD ξL μ pool E uFinal : Rat} {jobs : Nat}
    (s : EScale b (U.middle b) (U.pending b) n m t := U.eFixed large uE X Q scatter)
    (sEQ : s=U.eFixed large uE X Q scatter := by rfl)
    (ok : s.Permitted)
    (μ0 : 0<μ) (smallμ : 8*μ*((U.u:Rat)*(U.u:Rat))≤1)
    (r0 : 0≤cArmRadius b ξ z)
    (rBound : cArmRadius b ξ z≤(μ/8)*(b:Rat))
    (bCut : Arm.Nominal.drawCutoff μ≤b)
    (dCut : U.dCanonicalCutoff X.ΔD≤hostOrder b) (ΔD0 : 0<X.ΔD)
    (mCap : m≤2*hostOrder b)
    (pool0 : 0≤pool) (pool16 : pool≤1/16) (e0 : 0≤X.edge) (e16 : X.edge≤1/16)
    (draw : Arm.Draw b (U.middle b) (U.pending b) (U.armNominal large).prior
        ((U.armNominal large).bumped μ) (cArmRadius b ξ z) :=
      U.dCanonicalDraw large μ0 r0 smallμ rBound bCut)
    (pay : (U.armNominal large).RealPrices μ (cArmRadius b ξ z) draw pool X.edge)
    (accuracy : s.Accuracy (U.errors b) uFinal (tolerance b U.K))
    (edge : (b:Rat)*(8*X.edge)+(U.armNominal large).rowTicket μ (cArmRadius b ξ z) draw.rowDebt≤s.z-s.ΔD*(hostOrder b:Rat))
    (slot : (U.middle b:Rat)*(4*X.edge)+
        (U.armNominal large).colTicket μ (cArmRadius b ξ z) draw.colDebt ≤
      uFinal-s.ΔD*(hostOrder b:Rat))
    (transport : TransportPrices (cOccurrence b) ξ z E) (Esize : ESizeSlack s E)
    (Fsize : LongSlack b (U.long b) U.h U.l U.freeFloor (U.physicalDensity b) s.α s.τ s.Δ s.ΔD (70*E))
    (j2Pos : 1+cOccurrence b<jobs) (jobsQ : s.Q.jobs=(jobs:Rat))
    (uFloor : U.freeFloor≤uF)
    (ξ0 : 0≤ξ) (z0 : 0≤z)
    (graphFee : ξD≤ξ) (rowFee : ((11+6*cOccurrence b:Nat):Rat)+ξD≤ξ)
    (guestFee : ((8*(2*cOccurrence b):Nat):Rat)+ξD≤ξ)
    (nearFee : ((2*(1+cOccurrence b):Nat):Rat)+ξD≤ξ)
    (pinFee : ((2*cOccurrence b+2*(2*cOccurrence b):Nat):Rat)+ξD≤ξ)
    (star : z+(ξL+((2*CPrecharge.oddRadius (hostOrder b):Nat):Rat))/2≤s.jerr)
    (diag : (b:Rat)*(z+(ξL+((2*CPrecharge.oddRadius (hostOrder b):Nat):Rat))/2)≤s.ε) :
    Nonempty (AfterCRates U s z ξ ξD ξL jobs uE uF) := by
  obtain ⟨r,_,_⟩ := U.finite_afterC_rates_with_centers large X Q scatter s sEQ ok μ0 smallμ r0
    rBound bCut dCut ΔD0 mCap pool0 pool16 e0 e16 draw pay accuracy edge slot transport Esize Fsize
    j2Pos jobsQ uFloor ξ0 z0 graphFee rowFee guestFee nearFee pinFee star diag
  exact ⟨r⟩

end BHPT.PathCase.StageG.Orders
