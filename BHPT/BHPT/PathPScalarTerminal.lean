module
public import BHPT.PathPScalarCutoff
public import BHPT.PathCActualPrices
public import BHPT.PathDCanonicalPrices

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel CPrecharge PinMerge
variable {c d k b n m t : Nat} (U : Orders c d k)

theorem d_bump_le_edge : U.dBumpTick U.dEdgeTick≤U.dEdgeTick := by
  let R := U.dNoiseInv
  let A := U.poolEdgeLin
  let e := U.dEdgeTick
  let μ := U.dBumpTick e
  have v : (1:Rat)≤(U.v:Rat) := Rat.natCast_le_natCast.mpr (show 1≤U.v from U.positive.2.1)
  have u : (1:Rat)≤(U.u:Rat) := Rat.natCast_le_natCast.mpr (show 1≤U.u from U.positive.1)
  have vv := Rat.mul_le_mul_of_nonneg_right v (Rat.natCast_nonneg (a:=U.v))
  rw [Rat.one_mul] at vv
  have vge := Rat.le_trans v vv
  have q := Rat.mul_le_mul_of_nonneg_left vge (by decide +kernel : (0:Rat)≤8)
  rw [Rat.mul_one] at q
  have p := Rat.mul_le_mul_of_nonneg_left u (by decide +kernel : (0:Rat)≤12)
  rw [Rat.mul_one] at p
  have A1 : 1≤A := by
    unfold A poolEdgeLin poolLin densityInv
    have x := Rat.mul_le_mul_of_nonneg_right p (by decide +kernel : (0:Rat)≤8)
    have y := Rat.mul_le_mul_of_nonneg_left q (Rat.le_trans (by decide +kernel : (0:Rat)≤12) p)
    grind only
  have R1 : 1≤R := by
    unfold R dNoiseInv
    change 1≤64*A+198*(A*A)
    have a := Rat.mul_le_mul_of_nonneg_left A1 (by decide +kernel : (0:Rat)≤64)
    have b := Rat.mul_nonneg (Rat.le_trans (by decide +kernel : (0:Rat)≤1) A1)
      (Rat.le_trans (by decide +kernel : (0:Rat)≤1) A1)
    have c := Rat.mul_nonneg (by decide +kernel : (0:Rat)≤198) b
    grind only
  have r := price_meet_le (a:=1) (U.dBumpList e) (x:=e/(2*R)) (by simp [dBumpList,R])
  change μ≤e/(2*R) at r
  have rp := Rat.mul_pos (by decide +kernel : (0:Rat)<2)
    (by grind only : 0<R)
  apply Rat.le_of_mul_le_mul_right _ rp
  have x := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt rp)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt rp)] at x
  have e0 := Rat.le_of_lt U.dEdgeTick_pos
  have y := Rat.mul_le_mul_of_nonneg_left (show (1:Rat)≤2*R by grind only) e0
  rw [Rat.mul_one] at y
  exact Rat.le_trans x y

theorem p2_j2_wide (large : U.threshold≤b) {C j : Nat} (G : U.P2Bounds b C j) :
    17*oddRadius (hostOrder b)<U.pending b ∧ 1+cOccurrence b<U.rows b := by
  let N := (hostOrder b:Rat)
  let w := (U.v:Rat)
  have wp : 0<w := Rat.natCast_pos.mpr U.positive.2.1
  have rate := U.cTick_members (x:=(100*w)⁻¹) (by simp [rawCRates,w])
  have wp100 : 0<100*w := Rat.mul_pos (by decide +kernel) wp
  have r := Rat.mul_le_mul_of_nonneg_right rate (Rat.le_of_lt wp100)
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt wp100)] at r
  have rr := Rat.mul_le_mul_of_nonneg_right r (Rat.natCast_nonneg (a:=hostOrder b))
  have w' := (U.stocks large).duties
  rw [(U.row_sizes large).2.2.2.2.2] at w'
  have lower : N≤2*w*(U.rows b:Rat) := by
    simpa only [N,w,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr w'
  have rad := G.root
  have H := G.raw
  have small : 17*(oddRadius (hostOrder b):Rat)+2<(U.rows b:Rat) := by
    apply Rat.lt_of_mul_lt_mul_left _ (by grind only : 0≤2*w)
    have r0 : 0≤(oddRadius (hostOrder b):Rat) := Rat.natCast_nonneg
    have n0 : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
    have u := Rat.mul_le_mul_of_nonneg_left rad (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) (Rat.le_of_lt wp))
    have f := Rat.mul_le_mul_of_nonneg_left (show (2:Rat)≤U.rawCTick*N by grind only)
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) (Rat.le_of_lt wp))
    have z := Rat.mul_le_mul_of_nonneg_left u (by decide +kernel : (0:Rat)≤17)
    grind only
  have s : 17*oddRadius (hostOrder b)+2<U.rows b := Rat.natCast_lt_natCast.mp (by
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat];exact small)
  have p := (U.row_sizes large).2.2.2.2.2
  unfold cOccurrence
  omega

theorem p2_afterC_rates {C j scat : Nat} (G : U.P2Bounds b C j)
    (sizes : 40≤t ∧ hostOrder b≤t ∧ n≤U.long b*U.long b ∧
      t≤U.short b*U.rows b ∧ U.short b*U.rows b≤t+2*hostOrder b ∧ m≤2*hostOrder b)
    (scatter0 : 1≤scat) (scatterCap : (scat+1)*sampleScale (hostOrder b)≤hostOrder b ∧
      scat*(hostOrder b).log2^3≤hostOrder b)
    {z ξD ξL uF : Rat}
    (z0 : 0≤z) (zCap : z≤U.rawCTick*(hostOrder b:Rat))
    (Dcap : ξD≤U.rawCTick*(hostOrder b:Rat))
    (Lcap : ξL≤4*U.rawCTick*(hostOrder b:Rat))
    (uFloor : U.freeFloor≤uF) :
    let s := U.p2EScale (n:=n) (m:=m) (t:=t) G.order scat
    ∃ A : AfterCRates U s z (40*U.rawCTick*(hostOrder b:Rat)) ξD ξL
      (U.rows b) (U.sevenFree b) uF,
      A.F=(U.armNominal G.order).prior ∧ A.center=(U.armNominal G.order).endCenter := by
  intro s
  let X := U.p2ETicks b
  let e := U.dEdgeTick
  let θ := U.rawCTick
  let N := (hostOrder b:Rat)
  let μ := U.dBumpTick e
  let E := 40*θ*N
  let ξ := 40*θ*N
  let M := U.armNominal G.order
  let f := U.finishTick
  have b0 := M.b0
  have n0 : 0≤N := Rat.natCast_nonneg
  have h0 := U.rawCTick_pos
  have D0 := U.dEdgeTick_pos
  have μ0 := U.dBump_positive D0
  have ξ0 : 0≤ξ := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt h0)) n0
  have θN : 11≤θ*N := by have a:=G.raw;grind only
  have z1 := G.root
  have pad := rate_transport z1 θN Dcap
  rcases pad with ⟨p,gr,rr,gu,nn,pin⟩
  have p' : TransportPrices (cOccurrence b) ξ z E :=
    ⟨p.rootErr,p.oldInput,Rat.le_trans zCap p.drawInput,p.floor⟩
  have pin' : ((2*cOccurrence b+2*(2*cOccurrence b):Nat):Rat)+ξD≤ξ := by
    have a : 2*cOccurrence b+2*(2*cOccurrence b)≤8*(2*cOccurrence b) := by omega
    exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.natCast_le_natCast.mpr a)) gu
  have cap : cArmRadius b ξ z≤200*θ*N := by
    have H : radius (2*(2*cOccurrence b)) (11+6*cOccurrence b) ξ (θ*N)≤200*θ*N :=
      crop_radius_priced z1 θN
    apply Rat.le_trans _ H
    unfold cArmRadius radius
    have pay := Rat.natCast_le_natCast.mpr (show
      0+0+8*(2*(2*cOccurrence b))≤(11+6*cOccurrence b)+(11+6*cOccurrence b)+8*(2*(2*cOccurrence b)) by omega)
    grind only
  have root0 : 0≤cArmRadius b ξ z := by
    unfold cArmRadius radius
    have one := Rat.add_nonneg (Rat.add_nonneg ξ0 ξ0) (by decide +kernel : (0:Rat)≤1)
    exact Rat.add_nonneg Rat.natCast_nonneg (Rat.add_nonneg z0 one)
  have nB : N≤3*(b:Rat) := by
    have h : 0<b := M.bn
    simpa only [N,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr
      (show hostOrder b≤3*b from by unfold hostOrder;omega)
  have σ := U.p2Error_subordination
  have fitcap : cArmRadius b ξ z≤(μ/8)*(b:Rat) := by
    have q := Rat.mul_le_mul_of_nonneg_left nB
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤200) (Rat.le_of_lt h0))
    have x := Rat.mul_le_mul_of_nonneg_right σ.2.2.2.2.1 (Rat.natCast_nonneg (a:=b))
    change 4800*θ*(b:Rat)≤μ*(b:Rat) at x
    simp only [Rat.div_def] at *
    grind only
  obtain ⟨small,drawCut,price⟩ := U.canonical_d_prices G.order D0 root0 G.dPrice fitcap
  let D := U.dCanonicalDraw G.order μ0 root0 small fitcap drawCut
  change M.RealPrices μ (cArmRadius b ξ z) D (dPoolTick e) e at price
  have js : M.j≤M.b := by
    change U.middle b≤b
    have a := U.rounds b
    have h := (U.independent_pairs G.order).1
    unfold hostOrder at h
    omega
  have jq : M.j≤M.q := by
    change U.middle b≤U.pending b
    have a := (U.rounds b).2.1
    have b' := (U.row_sizes G.order).2.2.2.2.2
    omega
  have t1 : M.terminal≤1 := U.terminal_small G.order |> fun q=>by
    have r := (unit_pow ⟨Rat.le_of_lt M.prior_pos,U.prior_unit G.order⟩ 2).2
    change M.terminal≤M.prior^2/2 at q
    simp only [Rat.div_def] at *
    grind only
  have heavy := (U.d_bump_obligations D0 G.dPrice).2.2.2.2.2.2.2.1
  have tickets := M.bump_ticket_bounds μ0 root0 fitcap heavy
    (U.bump_rate_max G.order small) js jq drawCut t1
  change M.rowTicket μ (cArmRadius b ξ z) D.rowDebt≤16*μ*(b:Rat) ∧
    M.colTicket μ (cArmRadius b ξ z) D.colDebt≤18*μ*(b:Rat) ∧ _ at tickets
  have muE := U.d_bump_le_edge
  have eG := U.dEdge_members (x:=U.finishGraphTick/64) (by simp [dEdgeRates])
  have eF := U.dEdge_members (x:=U.finishTick/64) (by simp [dEdgeRates])
  have ΔG := U.dCard_members (x:=U.finishGraphTick/4) (by simp [dCardRates])
  have ΔF := U.dCard_members (x:=U.finishTick/4) (by simp [dCardRates])
  have eN := Rat.mul_le_mul_of_nonneg_right muE n0
  have ΔGb := Rat.mul_le_mul_of_nonneg_right ΔG n0
  have ΔFb := Rat.mul_le_mul_of_nonneg_right ΔF n0
  have eg := Rat.mul_le_mul_of_nonneg_right eG n0
  have ef := Rat.mul_le_mul_of_nonneg_right eF n0
  have bn : (b:Rat)≤N := Rat.natCast_le_natCast.mpr (by unfold hostOrder;omega)
  have jn : (U.middle b:Rat)≤N := Rat.natCast_le_natCast.mpr (Nat.div_le_self ..)
  have eb := Rat.mul_le_mul_of_nonneg_left bn (Rat.le_of_lt D0)
  have mb := Rat.mul_le_mul_of_nonneg_left bn (Rat.le_of_lt μ0)
  have ej := Rat.mul_le_mul_of_nonneg_left jn (Rat.le_of_lt D0)
  have row : (b:Rat)*(8*e)+M.rowTicket μ (cArmRadius b ξ z) D.rowDebt≤s.z-s.ΔD*N := by
    change _≤U.finishGraphTick*N-U.dCardTick*N
    simp only [Rat.div_def] at *
    grind only
  have col : (U.middle b:Rat)*(4*e)+M.colTicket μ (cArmRadius b ξ z) D.colDebt≤f*N-s.ΔD*N := by
    change _≤f*N-U.dCardTick*N
    simp only [Rat.div_def] at *
    grind only
  have star : z+(ξL+((2*oddRadius (hostOrder b):Nat):Rat))/2≤s.jerr := by
    change _≤3*E
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def]
    change z≤θ*N at zCap
    change ξL≤4*θ*N at Lcap
    have p := Rat.mul_nonneg (Rat.le_of_lt h0) n0
    unfold E
    grind only
  have diag : (b:Rat)*(z+(ξL+((2*oddRadius (hostOrder b):Nat):Rat))/2)≤s.ε := by
    change _≤3*E*(b:Rat)
    have x := Rat.mul_le_mul_of_nonneg_right star (Rat.natCast_nonneg (a:=b))
    change _≤3*E*(b:Rat) at x
    grind only
  have nW : 16*U.w≤hostOrder b := by
    have a := Nat.mul_le_mul_right U.w (show 1≤U.v from U.positive.2.1)
    rw [Nat.one_mul] at a
    have h := G.eHost.size
    omega
  obtain ⟨eSize,acc,long⟩ := U.p2_e_forecasts G.order scat nW G.finish
  have ok := U.p2_e_admissible_with_limit G.order G.eHost sizes scatter0 scatterCap
  have pool0 : 0≤dPoolTick e := Rat.mul_nonneg (Rat.le_of_lt D0) (by decide +kernel : (0:Rat)≤(144:Rat)⁻¹)
  have e16 := U.dEdge_members (x:=1/16) (by simp [dEdgeRates])
  have p16 : dPoolTick e≤1/16 := by unfold dPoolTick; change e≤1/16 at e16; simp only [Rat.div_def] at *;grind only
  exact U.finite_afterC_rates_with_centers G.order X (U.canonicalGuest b) scat s rfl ok μ0 small root0 fitcap drawCut
    G.dHost U.dCardTick_pos sizes.2.2.2.2.2 pool0 p16 (Rat.le_of_lt D0) e16 D price
    acc row col p' eSize long (U.p2_j2_wide G.order G).2 rfl uFloor ξ0 z0 gr rr gu nn pin' star diag

end BHPT.PathCase.StageG.Orders
