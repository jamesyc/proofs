module
public import BHPT.PathEFixedPhysical
public import BHPT.PathCFourthSpread

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine StageG.RoleFrame PinMerge
variable {c d k b n m t : Nat} (U : Orders c d k)

/-- Absolute tolerances in their proper units. The E cutoff uses
a static lower reserve, not the actual host-dependent rate. -/
structure ETicks where
  price : Rat
  edge : Rat
  old : Rat
  ΔD : Rat
  Δ : Rat
  η : Rat
  z : Rat
  γ : Rat
  ε : Rat
  jerr : Rat
  long : Rat
  clip : Rat

def eFixed (large : U.threshold≤b) (u : Rat) (X : ETicks) (Q : GuestScale) (scatter : Nat) :
    EScale b (U.middle b) (U.pending b) n m t :=
  let ρ := 1-(U.armNominal large).edgeCharge
  ⟨U.physicalDensity b,U.paidDensity large,1-X.price,1+X.price,u*(b:Rat),X.old,
    ρ-X.edge,ρ+X.edge,X.ΔD,X.Δ,U.sharedEF b,X.η,X.z,X.γ,X.ε,X.jerr,X.long,Q,
    hostOrder b,4,eRepairQuota t X.clip,(hostOrder b:Rat),(t:Rat),X.clip,scatter,U.poolAmpEdge 6 7⟩

theorem fixed_e_permitted_with_limit (large : U.threshold≤b)
    {u : Rat} (X : ETicks) (Q : GuestScale) {scatter C j : Nat}
    (g : let N := hostOrder b
      16≤N ∧ 16*U.w≤N ∧ 40≤t ∧ N≤t ∧ n≤U.long b*U.long b ∧
      t≤U.short b*U.rows b ∧ U.short b*U.rows b≤t+2*N ∧ m≤2*N)
    (u0 : 0<u) (uL : U.beforeFree b≤u)
    (Efloor : eRoomCutoff (U.poolAmpEdge 6 7) U.reserveMinimum X.Δ C j≤hostOrder b)
    (scatter0 : 1≤scatter) (scatterCap : (scatter+1)*sampleScale (hostOrder b)≤hostOrder b ∧
      scatter*(hostOrder b).log2^3≤hostOrder b)
    (ClipFloor : pressureCut 4 X.clip≤hostOrder b)
    (clip0 : 0<X.clip) (clipHi : X.clip≤1/40) (Δ0 : 0<X.Δ)
    (τhalf : U.sharedEF b≤1/2)
    (price0 : 0≤X.price) (priceSmall : X.price≤1/36)
    (edge0 : 0≤X.edge) (edgeSmall : X.edge≤1/16) (edgeGap : X.edge≤12/((U.v:Rat)*(U.w:Rat)))
    (z0 : 0≤X.z) (η0 : 0≤X.η) (old0 : 0≤X.old)
    (job : Q.jobs=(U.rows b:Rat))
    (mask : Q.Y=(U.short b:Rat)*u^2)
    (ends : Q.Z=2*(U.short b*U.rows b:Nat)/(hostOrder b:Rat)*u)
    (small : Q.window.anchors+Q.window.anchorErr≤(hostOrder b:Rat))
    (center0 : 0≤(b:Rat)*X.z+X.γ/2+X.ε)
    (tilt : (b:Rat)*X.z+X.γ/2+X.ε+((U.middle b:Rat)*(U.pending b:Rat))/4≤(t:Rat)/50)
    (error : U.physicalDensity b*(b:Rat)/2+2*((b:Rat)*X.z+X.γ/2+X.ε)+8*(hostOrder b:Rat)≤
      (b:Rat)^2/(4*((U.v:Rat)*(U.w:Rat))))
    (rate : 2*(u*(b:Rat))*X.edge+X.old+8+X.ΔD*(hostOrder b:Rat)≤
      X.price*((u*(b:Rat))*(U.paidDensity large)^2))
    (hits : 2*X.edge*Q.cost+X.old+X.ΔD*(hostOrder b:Rat)≤Q.hitErr)
    (slot : 6*Q.cost/(u*(b:Rat))+Q.hitErr/(u*(b:Rat)*U.paidDensity large)≤1/4)
    (counts : ∀ fm fp : Rat,(U.eFixed (n:=n) (m:=m) (t:=t) large u X Q scatter).central fm→
      (U.eFixed (n:=n) (m:=m) (t:=t) large u X Q scatter).central fp→∀ k,
      let P := Q.window.price fm fp (X.clip*(hostOrder b:Rat)) (X.clip*(t:Rat)) (eRepairQuota t X.clip) k
      0≤P.pinErr ∧ 0≤P.coreErr ∧ 0≤P.driftErr ∧ P.pinErr≤P.pin ∧ P.coreErr≤P.core ∧
      P.noise (u*(b:Rat)) (U.paidDensity large)+36*X.price≤U.sharedEF b/10 ∧
      2*P.noise (u*(b:Rat)) (U.paidDensity large)+54*X.price≤X.η) :
    (U.eFixed (n:=n) (m:=m) (t:=t) large u X Q scatter).Permitted := by
  let s := U.eFixed (n:=n) (m:=m) (t:=t) large u X Q scatter
  obtain ⟨N16,Nw,t40,Nt,nm,tm,Tt,m2⟩ := g
  have b0 := (U.armNominal large).bn
  have pn := U.path_density_unit large
  have pd := U.paidDensity_unit large
  have price16 : X.price≤1/16 := Rat.le_trans priceSmall (by decide +kernel)
  have L0 : 1/2≤s.l := by change _≤1-X.price; simp only [Rat.div_def] at *; grind only
  have C1 : X.price<1 := by simp only [Rat.div_def] at *; grind only
  have wt : 0<u*(b:Rat) := Rat.mul_pos u0 (Rat.natCast_pos.mpr b0)
  obtain ⟨au,bu,a,b'⟩ := U.priced_edge_band large Nw edge0 edgeSmall edgeGap
  have αu : 0≤s.α ∧ s.α≤1 := ⟨Rat.le_trans (by decide +kernel) au.1,au.2⟩
  have ρu := (U.arm_survival_unit large).1
  have Ru : 0≤1-(U.armNominal large).edgeCharge ∧ 1-(U.armNominal large).edgeCharge≤1 := ⟨Rat.le_trans (by decide +kernel : (0:Rat)≤999/1000) ρu.1,ρu.2⟩
  have rr : RateMargins (hostOrder b) s.initial s.d s.w s.l s.h s.oldErr s.α s.β s.ΔD s.Q :=
    e_rate_margins_finite ⟨Rat.le_of_lt pn.1,pn.2⟩ Ru αu bu pd.1 (Rat.le_trans pd.2 pn.2)
      wt old0 edge0 a b' rfl price0 C1 rate hits
  have r := e_repair_quota t40 (Rat.le_of_lt clip0) clipHi
  have jr : U.middle b≤hostOrder b := Nat.div_le_self ..
  have qr : U.pending b≤hostOrder b := Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..)
  have gR : U.long b≤hostOrder b := Nat.div_le_self ..
  have rowR : U.rows b≤hostOrder b := Nat.div_le_self ..
  have shortR : U.short b≤hostOrder b := Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) rowR)
  have nn := Nat.le_trans nm (Nat.mul_le_mul gR gR)
  have tt := Nat.le_trans tm (Nat.mul_le_mul shortR rowR)
  have floor := U.e_amplifier large L0 (Rat.mul_le_mul_of_nonneg_right uL Rat.natCast_nonneg)
  have room : Nonempty (SampleRoom (hostOrder b) m t scatter (U.poolAmpEdge 6 7) (U.sharedEF b) X.Δ) := by
    have lower := U.reserveMinimum_le_shared large
    have upper := U.sharedEF_one large
    obtain ⟨R⟩ := e_room_with_spread Efloor U.reserveMinimum_pos (Rat.le_trans lower upper) Δ0
      (U.poolAmpEdge_unit 6 7) m2 tt scatterCap
    exact (show Nonempty (SampleRoom (hostOrder b) m t scatter (U.poolAmpEdge 6 7) (U.sharedEF b) X.Δ)
      from ⟨R.raise_reserve lower upper⟩)
  have wq : 0≤Q.cost := Rat.add_nonneg Q.jobs0 Q.jobErr0
  have slots := e_slot_price wt pd.1 price0 price16 wq Q.hitErr0 slot priceSmall
  have slots' : slotCost s.w s.d s.l s.h s.Q.cost (s.Q.touches s.d)≤1-s.τ := by
    have h : (1/2:Rat)≤1-s.τ := by change _≤1-U.sharedEF b; simp only [Rat.div_def] at *; grind only
    exact Rat.le_trans slots h
  have physical := U.fixed_e_physical large Nw s (show 0<t by omega) nm tm Tt u0 price0 price16
    rfl rfl rfl rfl rfl job mask ends center0 tilt error counts
  exact ⟨by omega,Rat.le_trans pd.2 pn.2,z0,η0,rr,tilt,(show 0<hostOrder b from by omega),Rat.le_refl,
    Rat.natCast_le_natCast.mpr Nt,small,Rat.le_refl,clip0,ClipFloor,
    e_pressure_menu_count N16 jr qr nn tt,r.1,r.2,room,floor,scatter0,slots',physical⟩


theorem fixed_e_permitted (large : U.threshold≤b)
    {u : Rat} (X : ETicks) (Q : GuestScale) {scatter C j : Nat}
    (g : let N := hostOrder b
      16≤N ∧ 16*U.w≤N ∧ 40≤t ∧ N≤t ∧ n≤U.long b*U.long b ∧
      t≤U.short b*U.rows b ∧ U.short b*U.rows b≤t+2*N ∧ m≤2*N)
    (u0 : 0<u) (uL : U.beforeFree b≤u)
    (Efloor : eRoomCutoff (U.poolAmpEdge 6 7) U.reserveMinimum X.Δ C j≤hostOrder b)
    (scatter0 : 1≤scatter) (scatterCap : scatter≤C*((hostOrder b).log2+1)^j)
    (ClipFloor : pressureCut 4 X.clip≤hostOrder b)
    (clip0 : 0<X.clip) (clipHi : X.clip≤1/40) (Δ0 : 0<X.Δ)
    (τhalf : U.sharedEF b≤1/2)
    (price0 : 0≤X.price) (priceSmall : X.price≤1/36)
    (edge0 : 0≤X.edge) (edgeSmall : X.edge≤1/16) (edgeGap : X.edge≤12/((U.v:Rat)*(U.w:Rat)))
    (z0 : 0≤X.z) (η0 : 0≤X.η) (old0 : 0≤X.old)
    (job : Q.jobs=(U.rows b:Rat))
    (mask : Q.Y=(U.short b:Rat)*u^2)
    (ends : Q.Z=2*(U.short b*U.rows b:Nat)/(hostOrder b:Rat)*u)
    (small : Q.window.anchors+Q.window.anchorErr≤(hostOrder b:Rat))
    (center0 : 0≤(b:Rat)*X.z+X.γ/2+X.ε)
    (tilt : (b:Rat)*X.z+X.γ/2+X.ε+((U.middle b:Rat)*(U.pending b:Rat))/4≤(t:Rat)/50)
    (error : U.physicalDensity b*(b:Rat)/2+2*((b:Rat)*X.z+X.γ/2+X.ε)+8*(hostOrder b:Rat)≤
      (b:Rat)^2/(4*((U.v:Rat)*(U.w:Rat))))
    (rate : 2*(u*(b:Rat))*X.edge+X.old+8+X.ΔD*(hostOrder b:Rat)≤
      X.price*((u*(b:Rat))*(U.paidDensity large)^2))
    (hits : 2*X.edge*Q.cost+X.old+X.ΔD*(hostOrder b:Rat)≤Q.hitErr)
    (slot : 6*Q.cost/(u*(b:Rat))+Q.hitErr/(u*(b:Rat)*U.paidDensity large)≤1/4)
    (counts : ∀ fm fp : Rat,(U.eFixed (n:=n) (m:=m) (t:=t) large u X Q scatter).central fm→
      (U.eFixed (n:=n) (m:=m) (t:=t) large u X Q scatter).central fp→∀ k,
      let P := Q.window.price fm fp (X.clip*(hostOrder b:Rat)) (X.clip*(t:Rat)) (eRepairQuota t X.clip) k
      0≤P.pinErr ∧ 0≤P.coreErr ∧ 0≤P.driftErr ∧ P.pinErr≤P.pin ∧ P.coreErr≤P.core ∧
      P.noise (u*(b:Rat)) (U.paidDensity large)+36*X.price≤U.sharedEF b/10 ∧
      2*P.noise (u*(b:Rat)) (U.paidDensity large)+54*X.price≤X.η) :
    (U.eFixed (n:=n) (m:=m) (t:=t) large u X Q scatter).Permitted := by
  have lim := Nat.le_trans (Nat.le_max_right ..) Efloor
  have cap := path_room_cap C j (hostOrder b) scatter (Nat.le_trans (Nat.le_max_left ..) lim) scatterCap
  exact U.fixed_e_permitted_with_limit large X Q g u0 uL Efloor scatter0 cap ClipFloor clip0 clipHi
    Δ0 τhalf price0 priceSmall edge0 edgeSmall edgeGap z0 η0 old0 job mask ends small center0 tilt
    error rate hits slot counts

end BHPT.PathCase.StageG.Orders
