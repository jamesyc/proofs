module
public import BHPT.PathEFixedScale
public import BHPT.PathPScalarAfterE
public import BHPT.PathETiltFeasible

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine PinMerge
variable {c d k b n m t : Nat} (U : Orders c d k)

structure EAdmitClock (b : Nat) (C j : Nat) : Prop where
  menu : U.eStaticHeights C j≤hostOrder b
  size : 4096*(U.v*U.w)≤hostOrder b
  tilts : 32*(U.v*U.v)≤hostOrder b
  round : 8≤U.eShapeTick*(hostOrder b:Rat)^2
  pool : 64*U.ePoolInv≤U.ePoolTick*(hostOrder b:Rat)

theorem p2_e_admissible_with_limit (large : U.threshold≤b) {C j scat : Nat}
    (clock : U.EAdmitClock b C j)
    (sizes : 40≤t ∧ hostOrder b≤t ∧ n≤U.long b*U.long b ∧
      t≤U.short b*U.rows b ∧ U.short b*U.rows b≤t+2*hostOrder b ∧ m≤2*hostOrder b)
    (scatter0 : 1≤scat) (scatterCap : (scat+1)*sampleScale (hostOrder b)≤hostOrder b ∧
      scat*(hostOrder b).log2^3≤hostOrder b) :
    (U.p2EScale (n:=n) (m:=m) (t:=t) large scat).Permitted := by
  let N := (hostOrder b:Rat)
  let B := (b:Rat)
  let X := U.p2ETicks b
  let E := 40*U.rawCTick*N
  let Q := U.canonicalGuest b
  let s := U.p2EScale (n:=n) (m:=m) (t:=t) large scat
  obtain ⟨t40,tN,nL,tL,tU,m2⟩ := sizes
  have uL := U.sevenFree_unit large
  have up : 0<U.sevenFree b := by have q:=U.beforeFree_pos large;have h:=uL.1;grind only
  have z0 := U.finishGraphTick_pos
  have c0 := U.rawCTick_pos
  have ε0 := U.eShapeTick_pos
  have δ0 := U.dCardTick_pos
  have η0 := U.finishTick_positive
  have e0 := U.dEdgeTick_pos
  have price0 := U.ePoolTick_pos
  have N0 : 0≤N := Rat.natCast_nonneg
  have B0 : 0≤B := Rat.natCast_nonneg
  have E0 : 0≤E := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt c0)) N0
  have EV : 0≤3*E*B := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) E0) B0
  let V := B*X.z+X.γ/2+X.ε
  have V0 : 0≤V := by
    change 0≤B*(U.finishGraphTick*N)+(3*E*B)/2+3*E*B
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg B0 (Rat.mul_nonneg (Rat.le_of_lt z0) N0))
      (Rat.mul_nonneg EV (by decide +kernel))) EV
  have Bn : B≤N := Rat.natCast_le_natCast.mpr (by unfold hostOrder;omega)
  have Sub := U.p2Error_subordination
  have c := Rat.mul_le_mul_of_nonneg_right Sub.2.2.2.1 (Rat.mul_nonneg B0 N0)
  have cb := Rat.mul_le_mul_of_nonneg_right Bn N0
  have cz := Rat.mul_le_mul_of_nonneg_left cb (Rat.le_of_lt z0)
  have hb : V≤(2*U.finishGraphTick)*(N*N) := by
    change B*(U.finishGraphTick*N)+(3*E*B)/2+3*E*B≤_
    unfold E at *
    simp only [Rat.div_def] at *
    grind only
  have vi : 0<((U.v:Rat)*(U.v:Rat)) := Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1)
    (Rat.natCast_pos.mpr U.positive.2.1)
  have wi : 0<((U.v:Rat)*(U.w:Rat)) := Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1)
    (Rat.natCast_pos.mpr U.positive.2.2.1)
  have graph1 := U.graphTick_members (x:=(3200*((U.v:Rat)*(U.v:Rat)))⁻¹) (by simp [finishGraphRates])
  have graph2 := U.graphTick_members (x:=(2048*((U.v:Rat)*(U.w:Rat)))⁻¹) (by simp [finishGraphRates])
  have a := Rat.mul_le_mul_of_nonneg_right graph1 (Rat.mul_nonneg N0 N0)
  have z := Rat.mul_le_mul_of_nonneg_right graph2 (Rat.mul_nonneg N0 N0)
  have tiltRaw : V≤N^2/(1600*((U.v:Rat)*(U.v:Rat))) := by
    have p := Rat.mul_le_mul_of_nonneg_left a (by decide +kernel : (0:Rat)≤2)
    have q : (3200*((U.v:Rat)*(U.v:Rat)))⁻¹*2=(1600*((U.v:Rat)*(U.v:Rat)))⁻¹ := by
      rw [Rat.inv_mul_rev,Rat.inv_mul_rev]; grind only
    have left : (2*U.finishGraphTick)*(N*N)=2*(U.finishGraphTick*(N*N)) := by grind only
    have right : 2*((3200*((U.v:Rat)*(U.v:Rat)))⁻¹*(N*N))=N^2/(1600*((U.v:Rat)*(U.v:Rat))) := by
      rw [show 2*((3200*((U.v:Rat)*(U.v:Rat)))⁻¹*(N*N))=
        (N*N)*((3200*((U.v:Rat)*(U.v:Rat)))⁻¹*2) by grind only,q]
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def]
    rw [←left,right] at p
    exact Rat.le_trans hb p
  have stockRaw : V≤N^2/(1024*((U.v:Rat)*(U.w:Rat))) := by
    have p := Rat.mul_le_mul_of_nonneg_left z (by decide +kernel : (0:Rat)≤2)
    have q : (2048*((U.v:Rat)*(U.w:Rat)))⁻¹*2=(1024*((U.v:Rat)*(U.w:Rat)))⁻¹ := by
      rw [Rat.inv_mul_rev,Rat.inv_mul_rev]; grind only
    have left : (2*U.finishGraphTick)*(N*N)=2*(U.finishGraphTick*(N*N)) := by grind only
    have right : 2*((2048*((U.v:Rat)*(U.w:Rat)))⁻¹*(N*N))=N^2/(1024*((U.v:Rat)*(U.w:Rat))) := by
      rw [show 2*((2048*((U.v:Rat)*(U.w:Rat)))⁻¹*(N*N))=
        (N*N)*((2048*((U.v:Rat)*(U.w:Rat)))⁻¹*2) by grind only,q]
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def]
    rw [←left,right] at p
    exact Rat.le_trans hb p
  have tilt := U.tilt_paid_roster large clock.tilts tU tiltRaw
  have stock := U.e_paid_stock_clock large clock.size stockRaw
  have D16 := U.dEdge_members (x:=1/16) (by simp [dEdgeRates])
  have DGap := U.dEdge_members (x:=12/((U.v:Rat)*(U.w:Rat))) (by simp [dEdgeRates])
  rcases U.eWindowPrices with ⟨pc,ε1,clip0,_,cliphi,_,_,_,_,slotSmall⟩
  have slot := U.e_slot_fixed large up uL.1 (Q:=Q) rfl Rat.le_refl Rat.le_refl (Rat.le_of_lt ε0) slotSmall
  let O := 2800*U.rawCTick
  let δ := U.ePoolTick/(8*U.ePoolInv)
  have d' := U.dEdge_members (x:=U.ePoolTick/(16*U.ePoolInv)) (by simp [dEdgeRates])
  have Pδ : 0<δ := Rat.mul_pos price0 (Rat.inv_pos.mpr
    (Rat.mul_pos (by decide +kernel) U.ePoolInv_pos))
  have x := U.dCard_members (x:=δ) (by simp [δ,dCardRates])
  have oo : O≤δ := Rat.le_trans Sub.2.1 (U.oldE_members (x:=δ) (by simp [δ,oldERates]))
  have ex := U.dEdge_members (x:=U.eShapeTick/16) (by simp [dEdgeRates])
  have hx := U.dCard_members (x:=U.eShapeTick/4) (by simp [dCardRates])
  have ox := Rat.le_trans Sub.2.1 (U.oldE_members (x:=U.eShapeTick/4) (by simp [oldERates]))
  have dif : 8≤δ*N := by
    have q : 0<8*U.ePoolInv := Rat.mul_pos (by decide +kernel) U.ePoolInv_pos
    apply Rat.le_of_mul_le_mul_right _ q
    change _≤U.ePoolTick/(8*U.ePoolInv)*N*(8*U.ePoolInv)
    rw [show U.ePoolTick/(8*U.ePoolInv)*N*(8*U.ePoolInv)=
        (U.ePoolTick/(8*U.ePoolInv)*(8*U.ePoolInv))*N by grind only,
      Rat.div_mul_cancel (Rat.ne_of_gt q)]
    have h := clock.pool
    grind only
  have rate : (2*U.dEdgeTick+O+δ+U.dCardTick)*U.ePoolInv≤U.ePoolTick := by
    have h := Rat.mul_le_mul_of_nonneg_right d' (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤16)
      (Rat.le_of_lt U.ePoolInv_pos))
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) U.ePoolInv_pos))] at h
    have t : δ*U.ePoolInv=U.ePoolTick/8 := by
      have d := Rat.mul_inv_cancel (U.ePoolInv) (Rat.ne_of_gt U.ePoolInv_pos)
      unfold δ
      simp only [Rat.div_def,Rat.inv_mul_rev]
      grind only
    have a := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt U.ePoolInv_pos)
    have b := Rat.mul_le_mul_of_nonneg_right oo (Rat.le_of_lt U.ePoolInv_pos)
    rw [t] at a b
    simp only [Rat.div_def] at *
    grind only
  have hit : 4*U.dEdgeTick+O+U.dCardTick≤U.eShapeTick := by
    simp only [Rat.div_def] at *
    grind only
  have old : X.old≤O*N := by unfold X p2ETicks O; dsimp only; grind only
  have paid := U.e_rate_clock large Q uL.1 uL.2 rfl Rat.le_refl
    (Rat.le_trans ε1 (by decide +kernel)) (Rat.le_of_lt e0) (Rat.le_of_lt Pδ)
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt c0)) (Rat.le_of_lt δ0)
    dif old rate hit Rat.le_refl
  have scatter1 := U.canonical_anchors large
  have nW : 16*U.w≤hostOrder b := by
    have a : 1≤U.v := U.positive.2.1
    have z := Nat.mul_le_mul_right U.w a
    rw [Nat.one_mul] at z
    have h := clock.size
    omega
  have n16 : 16≤hostOrder b := by have := U.positive.2.2.1;omega
  have G : 16≤hostOrder b ∧ 16*U.w≤hostOrder b ∧ 40≤t ∧ hostOrder b≤t ∧
      n≤U.long b*U.long b ∧ t≤U.short b*U.rows b ∧ U.short b*U.rows b≤t+2*hostOrder b ∧
      m≤2*hostOrder b := ⟨n16,nW,t40,tN,nL,tL,tU,m2⟩
  have Efloor := Nat.le_trans (Nat.le_max_right ..) clock.menu
  have ClipFloor := Nat.le_trans (Nat.le_max_left ..) clock.menu
  have oldN : 0≤X.old := Rat.mul_nonneg (by decide +kernel) E0
  have tm : t≤hostOrder b*hostOrder b := Nat.le_trans tL
    (Nat.mul_le_mul (Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..)))
      (Nat.div_le_self ..))
  refine U.fixed_e_permitted_with_limit large X Q G up uL.1 Efloor scatter0 scatterCap ClipFloor clip0 cliphi
    U.eCardTick_pos (U.sharedEF_half large) (Rat.le_of_lt price0) pc (Rat.le_of_lt e0) D16 DGap
    (Rat.mul_nonneg (Rat.le_of_lt z0) N0) (Rat.le_of_lt η0) oldN rfl rfl rfl scatter1 V0 tilt stock
    paid.1 paid.2 slot ?_
  intro fm fp a b' k'
  have dial (x : Rat) (h : s.central x) : 123/100≤x ∧ x≤127/100 := by
    let A := ((U.middle b:Rat)*(U.pending b:Rat))/4
    have A0 : 0≤A := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=U.middle b))
      (Rat.natCast_nonneg (a:=U.pending b))) (by decide +kernel : (0:Rat)≤(4:Rat)⁻¹)
    change Near (x*t) (5*(t:Rat)/4-A) V at h
    change V+A≤(t:Rat)/50 at tilt
    have l := h.down
    have m := h.up
    have p := Rat.natCast_pos.mpr (show 0<t by omega)
    have e : (123/100)*(t:Rat)≤5*(t:Rat)/4-(t:Rat)/50 := by simp only [Rat.div_def];grind only
    have f : 5*(t:Rat)/4+(t:Rat)/50≤(127/100)*(t:Rat) := by simp only [Rat.div_def];grind only
    constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind only
  exact U.canonical_e_counts large tm clock.round (dial fm a) (dial fp b') k'


theorem p2_e_admissible (large : U.threshold≤b) {C j scat : Nat}
    (clock : U.EAdmitClock b C j)
    (sizes : 40≤t ∧ hostOrder b≤t ∧ n≤U.long b*U.long b ∧
      t≤U.short b*U.rows b ∧ U.short b*U.rows b≤t+2*hostOrder b ∧ m≤2*hostOrder b)
    (scatter0 : 1≤scat) (scatterCap : scat≤C*((hostOrder b).log2+1)^j) :
    (U.p2EScale (n:=n) (m:=m) (t:=t) large scat).Permitted := by
  have e : eRoomCutoff (U.poolAmpEdge 6 7) U.reserveMinimum U.eCardTick C j≤hostOrder b :=
    Nat.le_trans (Nat.le_max_right ..) clock.menu
  have lim := Nat.le_trans (Nat.le_max_right ..) e
  have cap := path_room_cap C j (hostOrder b) scat (Nat.le_trans (Nat.le_max_left ..) lim) scatterCap
  exact U.p2_e_admissible_with_limit large clock sizes scatter0 cap

end BHPT.PathCase.StageG.Orders
