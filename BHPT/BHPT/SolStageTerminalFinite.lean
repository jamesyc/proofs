module
public import BHPT.SolStageTerminalGeometryPack
public import BHPT.PhysicalSquaredGuard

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
open SmallMenu PinSample

variable {β τ η : Rat} {amp : Nat} {a : Rat} (a0 : 0<a)
variable (pos : 0<τ)

local notation "v" => hostOrder n
local notation "V" => ((hostOrder n):Rat)
local notation "load" => thinLoad (hostOrder n) Ld
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "h" => (4*(t*(d+1))+2)
local notation "degreeCap" => (reserve β (hostOrder n))
local notation "payQ" => (dyadicScale (hostOrder n) 3 (τ*V) (Rat.mul_pos pos (Rat.natCast_pos.mpr J.v0)))
local notation "p₀" => (2*Chart^4/((hostOrder n):Rat))
local notation "guest" => skeletonPerGuest (hostOrder n) w K
local notation "oldWidth" => (X.columnCap*guest:Nat)
local notation "edge" => (oldWidth+1)
local notation "slot" => (guest+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "rail" => railWidth (hostOrder n) w K l r D₀ pair load load
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r):Nat)
local notation "tollV" => signedToll (hostOrder n) rail slot edge D₀ b r Chart α δ e p₀ z bill err


local notation "collect" => captureCost (hostOrder n) shadow (primaryBits τ) X.columnCap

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




private theorem fixedMassPos {m : Rat} (q : 1≤m) : 0<m := by grind

local notation "schedule" => Leaf.terminalSchedule aStar κStar
  (TipPlan.floor_pos a0 C.δ0 C.κ0 (fixedMassPos J.m1))
  (TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1)
  (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))

/-- Constants that can be fixed before the host and its scaffold are sampled. -/
structure TerminalFixed (γ : Rat) : Prop where
  γ0 : 0<γ
  γ1 : γ≤1
  τ0 : 0<τ
  τsmall : τ≤γ/32
  depth : (c₀:Rat)*τ≤γ/8
  normal : 2*norm*τ≤γ/8
  εsmall : C.ε≤γ
  βsmall : β≤γ
  paintBias : bias≤γ/32
  slotBias : J.M*bias≤γ/16
  capture : (624/2617:Rat)*ticket*τ≤γ/16
  diagonal : aStar+6*γ≤C.leaf*J.b*C.ρ/3
  clipF : δ≤C.ρ^3/8
  lowerF : aStar≤C.ρ^3/4
  εfRoom : 5*γ≤(schedule).epsilon
  τfRoom : γ≤(schedule).near

def terminalWidthTick (γ κ ρ M uFee : Rat) : Rat :=
  min γ (ρ^3/8)/(32+32*(κ/20)⁻¹+144*uFee+16*M)

private theorem terminal_width_prices {γ κ ρ M T : Rat}
    (g0 : 0<γ) (k0 : 0<κ) (r0 : 0<ρ) (m0 : 0≤M) (t0 : 0≤T) :
    let q := terminalWidthTick γ κ ρ M T
    0<q ∧ q≤γ/32 ∧ q≤ρ^3/8 ∧ (2*(κ/20)⁻¹)*q≤γ/16 ∧
      (9*T)*q≤γ/16 ∧ M*q≤γ/16 := by
  intro q
  let A := (κ/20)⁻¹
  let y := 32+32*A+144*T+16*M
  have A0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos k0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))
  have a0 : 0≤A := A0
  have Y : 0<y := by dsimp [y];grind only
  have r : 0<ρ^3/8 := Rat.mul_pos (Rat.pow_pos r0) (Rat.inv_pos.mpr (by decide))
  have N : 0<min γ (ρ^3/8) := by rw [Rat.min_def]; split <;> assumption
  have q0 : 0<q := Rat.mul_pos N (Rat.inv_pos.mpr Y)
  have eq : q*y=min γ (ρ^3/8) := Rat.div_mul_cancel (Rat.ne_of_gt Y)
  have a : q*y≤γ := by rw [eq,Rat.min_def];split <;> grind only
  have b : q*y≤ρ^3/8 := by rw [eq,Rat.min_def];split <;> grind only
  have qb (x : Rat) (xl : x≤y) := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left xl (Rat.le_of_lt q0)) a
  have q32 := qb 32 (by dsimp [y];grind only)
  have qmul := qb (32*A) (by dsimp [y];grind only)
  have qt := qb (144*T) (by dsimp [y];grind only)
  have qm := qb (16*M) (by dsimp [y];grind only)
  have qr := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (show (1:Rat)≤y by dsimp [y];grind only) (Rat.le_of_lt q0)) b
  simp only [Rat.mul_one,Rat.div_def] at qr
  exact ⟨q0,by grind only,qr,by grind only,by grind only,by grind only⟩

def terminalGeometryCutoff (γ : Rat) : Nat :=
  max (14*2^(2*primaryBits τ)) (max
    (bulkGuardCutoff (16*H^2) (2*j) (2^(2*primaryBits τ):Nat) (terminalWidthTick γ C.κ C.ρ J.M ticket))
    (max (bulkGuardCutoff (5*(6*H₀)^2) (2*j₁) J.M C.ζ) (schedule).cutoff))

private theorem capture_ticket {v₁ k₁ e₁ m₁ : Nat} {T τ γ : Rat}
    (v0 : 0<v₁) (_τ0 : 0<τ) (T0 : 0≤T)
    (good : Screen v₁ k₁ e₁) (c : k₁*m₁≤blockSize v₁ e₁) (chi : (2617:Rat)≤τ*((2^e₁:Nat):Rat))
    (tiny : (624/2617:Rat)*T*τ≤γ/16) :
    T*((2*captureCost v₁ k₁ e₁ m₁:Nat):Rat)/((v₁:Rat)*(v₁:Rat))≤γ/16 := by
  have h0 := Rat.natCast_le_natCast.mpr (capture_scaled v₁ k₁ e₁ m₁ good c)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h0 ⊢
  have two := Rat.natCast_pos.mpr (Nat.pow_pos (a:=2) (n:=e₁) (by decide))
  have V0 := Rat.natCast_pos.mpr v0
  have sq := Rat.mul_pos V0 V0
  have t' := Rat.mul_le_mul_of_nonneg_left h0 (Rat.mul_nonneg (by decide : (0:Rat)≤2) T0)
  have x : T*(2*(captureCost v₁ k₁ e₁ m₁:Rat))/((v₁:Rat)*(v₁:Rat))≤624*T/((2^e₁:Nat):Rat) := by
    let vv := ((v₁:Rat)*(v₁:Rat))
    let p := ((2^e₁:Nat):Rat)
    let n := T*(2*(captureCost v₁ k₁ e₁ m₁:Rat))
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos sq two)
    change n/vv*(vv*p)≤624*T/p*(vv*p)
    rw [←Rat.mul_assoc (n/vv) vv p,Rat.div_mul_cancel (Rat.ne_of_gt sq)]
    rw [Rat.mul_comm vv p,←Rat.mul_assoc (624*T/p) p vv,Rat.div_mul_cancel (Rat.ne_of_gt two)]
    dsimp [n,p,vv]
    grind only
  have y : 624*T/((2^e₁:Nat):Rat)≤(624/2617:Rat)*T*τ := by
    apply Rat.le_of_mul_le_mul_right _ two
    rw [Rat.div_mul_cancel (Rat.ne_of_gt two)]
    have q := Rat.mul_le_mul_of_nonneg_left chi (Rat.mul_nonneg
      (by decide +kernel : (0:Rat)≤624/2617) T0)
    have eQ : (624/2617:Rat)*2617=624 := by decide +kernel
    grind only
  exact Rat.le_trans x (Rat.le_trans y tiny)


set_option maxHeartbeats 1300000 in
/-- One finite squared-polylogarithmic cutoff pays all deterministic
terminal rows simultaneously; no atom-size-dependent geometric search. -/
theorem terminal_geometry_from_cutoff (γ : Rat)
    (F₀ : S.TerminalFixed crop X (J:=J) (C:=C) α δ (c₀:=c₀) (β:=β) (τ:=τ) a0 γ)
    (aα : 0≤α) (ρ0 : 0<C.ρ)
    (degreeEq : D₀=X.bound.fixedDegree)
    (radius : h+h≤r)
    (guards : GuardScale v w K D₀ b J.a X.columnCap r (H*((v).log2.log2+1)^j))
    (large : S.terminalGeometryCutoff crop X (J:=J) (C:=C) α (H₀:=H₀) (j₁:=j₁)
      (H:=H) (j:=j) (τ:=τ) a0 γ≤v) :
    S.TerminalGeometry crop X (J:=J) (C:=C) t r D₀ b α d δ
      (H₀:=H₀) (j₁:=j₁) (c₀:=c₀) (β:=β) (τ:=τ) a0 γ := by
  let all := fullGuard v w K D₀ b J.a X.columnCap r
  let χ := primaryBits τ
  let q := terminalWidthTick γ C.κ C.ρ J.M ticket
  let shell := ((D₀+1)^r+X.columnCap:Nat)
  let cap := X.columnCap
  have γ0 := F₀.γ0
  have M0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have CInv := Rat.le_of_lt (Rat.inv_pos.mpr C.joint_floor.1)
  have ticket0 : 0≤ticket := Rat.mul_nonneg CInv (Rat.mul_nonneg CInv aα)
  obtain ⟨q0,q32,qρ,qClip,qS,qM⟩ := terminal_width_prices γ0 C.κ0 ρ0 M0 ticket0
  have V0 := Rat.natCast_pos.mpr J.v0
  have V0' := Rat.le_of_lt V0
  have Vne := Rat.ne_of_gt V0
  simp only [terminalGeometryCutoff,Nat.max_le] at large
  have pow0 : 0<(2:Nat)^(2*χ) := Nat.pow_pos (by decide)
  obtain ⟨area,ratio⟩ := guard_square J.v0 pow0 q0 guards large.2.1
  have p := guard_parts_big («v»:=v) (w:=w) (K:=K) (D:=D₀) (b:=b) (a:=J.a) (m:=cap) (r:=r)
  have one : 1≤all := p.1
  have wide : shadow≤all := p.2.2.1
  have shellB : shell≤all := p.2.2.2.2.1
  have capB : cap≤all := Nat.le_trans (Nat.le_succ _) p.2.1
  have sq : all≤all^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ one
  have g : ∀ x≤all,(x:Rat)/V≤q := fun x hh => ratio x (Nat.le_trans hh sq)
  have g' : ∀ x≤all,(x:Rat)≤q*V := by
    intro x hx
    have hh := Rat.mul_le_mul_of_nonneg_right (g x hx) V0'
    rwa [Rat.div_mul_cancel Vne] at hh
  have farB : (D₀+1)^(h+h)≤(D₀+1)^r :=
    Nat.pow_le_pow_right (Nat.succ_pos _) radius
  have sizes : guest≤all ∧ 2*oldWidth≤all ∧
      oldWidth+2*(guest+(D₀+1)^(h+h))≤all ∧
      guest+oldWidth+(D₀+1)^r+J.a+2≤all := by
    change _ ∧ _ ∧ _ ∧ _ 
    dsimp only [all,fullGuard]
    omega
  have r8 : q≤γ := by grind only
  have fbig := Rat.mul_le_mul_of_nonneg_right r8 V0'
  have δB : (shell:Rat)*clipBill≤γ/16 := by
    have x := Rat.mul_le_mul_of_nonneg_left (g shell shellB)
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt (Rat.inv_pos.mpr
        (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))))
    simp only [Rat.div_def] at x
    have y : (shell:Rat)*clipBill=(2*(C.κ/20)⁻¹)*((shell:Rat)*V⁻¹) := by grind only
    rw [y]
    exact Rat.le_trans x qClip
  have sB : (shadow:Rat)*clipBill≤γ/16 := by
    have x := Rat.mul_le_mul_of_nonneg_left (g shadow wide)
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt (Rat.inv_pos.mpr
        (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))))
    simp only [Rat.div_def] at x
    have y : (shadow:Rat)*clipBill=(2*(C.κ/20)⁻¹)*((shadow:Rat)*V⁻¹) := by grind only
    rw [y]
    exact Rat.le_trans x qClip
  have v4 : 4≤v := Nat.le_trans (by omega : 4≤14*2^(2*χ)) large.1
  have ceil : TipBook.markedClipCutoff D₀ r cap (C.κ/20) (γ/4)≤v := by
    let u := (shell:Rat)*2*(C.κ/20)⁻¹/(γ/4)
    have a0' := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))
    have g4 : 0<γ/4 := Rat.mul_pos γ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<4))
    have u0 : 0≤u := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg Rat.natCast_nonneg (by decide)) a0') (Rat.le_of_lt (Rat.inv_pos.mpr g4))
    have f := Rat.mul_le_mul_of_nonneg_right δB V0'
    rw [show (shell:Rat)*clipBill*V=(shell:Rat)*2*(C.κ/20)⁻¹ by
      rw [show (shell:Rat)*clipBill*V=(shell:Rat)*2*(C.κ/20)⁻¹*(V⁻¹*V) by grind only,
        Rat.inv_mul_cancel _ Vne,Rat.mul_one]] at f
    have fx : u≤V/4 := by
      apply Rat.le_of_mul_le_mul_right _ g4
      change (shell:Rat)*2*(C.κ/20)⁻¹/(γ/4)*(γ/4)≤_
      rw [Rat.div_mul_cancel (Rat.ne_of_gt g4)]
      grind only
    have e := (natCeil_between u u0).2
    have j4 : (4:Rat)≤V := Rat.natCast_le_natCast.mpr v4
    have c : (natCeil u:Rat)+1≤V := by grind only
    change natCeil u+1≤v
    exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_add,Rat.natCast_ofNat] using c)
  have exactShield : Screen v shadow χ := by
    have den : 5≤χ := by dsimp [χ,primaryBits];omega
    exact ⟨den,(Nat.le_div_iff_mul_le pow0).mpr
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans wide sq)) area),large.1⟩
  have sqCap : shadow*cap≤blockSize v χ := by
    have pow : (2:Nat)^χ≤2^(2*χ) := Nat.pow_le_pow_right (by decide) (by omega)
    have c : shadow*cap≤all^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul wide capB
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (Nat.le_trans (Nat.mul_le_mul c pow) area)
  have den : (2617:Rat)≤τ*((2^χ:Nat):Rat) := by
    apply large_charge F₀.τ0 (by decide)
    exact Nat.le_trans (show natCeil (2617/τ)≤χ by unfold χ primaryBits;omega)
      (Nat.le_of_lt Nat.lt_two_pow_self)
  have capture := capture_ticket J.v0 F₀.τ0 ticket0 exactShield sqCap den F₀.capture
  have radPrice := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (g shadow wide)
    (Rat.mul_nonneg (by decide : (0:Rat)≤9) ticket0)) qS
  have pm : J.M*(q*V)≤γ/16*V := by
    simpa only [Rat.mul_assoc] using Rat.mul_le_mul_of_nonneg_right qM V0'
  have slotPrice := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (g' _ sizes.2.2.2) M0) pm
  refine ⟨F₀.γ0,F₀.γ1,radius,F₀.τsmall,F₀.depth,F₀.normal,F₀.εsmall,F₀.βsmall,?_,
    F₀.paintBias,F₀.slotBias,degreeEq ▸ ceil,?_,?_,capture,?_,large.2.2.1,?_,
    ?_,?_,?_,?_,F₀.diagonal,large.2.2.2,F₀.clipF,F₀.lowerF,F₀.εfRoom,F₀.τfRoom,?_,?_⟩
  · have u := Rat.le_trans (g 1 one) q32
    simpa only [Rat.natCast_ofNat,Rat.div_def,Rat.one_mul] using u
  · rw [←degreeEq]
    exact Rat.le_trans δB (by grind only)
  · exact Rat.le_trans sB (by grind only)
  · simpa only [Rat.div_def,Rat.mul_assoc] using radPrice
  · simpa only [Rat.div_def,Rat.mul_assoc,Rat.mul_comm (16:Rat)⁻¹] using slotPrice
  · simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.le_trans (g' _ sizes.2.1) fbig
  · exact Rat.le_trans (g' _ sizes.1) fbig
  · exact Rat.le_trans (g' _ capB) fbig
  · exact Rat.le_trans (g' _ (Nat.le_trans farB (Nat.le_trans (Nat.le_add_right _ _) shellB))) fbig
  · simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using
      Rat.le_trans (g' _ sizes.2.1) (Rat.mul_le_mul_of_nonneg_right qρ V0')
  · simpa only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] using
      Rat.le_trans (g' _ sizes.2.2.1) (Rat.mul_le_mul_of_nonneg_right qρ V0')

end BHPT.AtomPrep.Decomp.Stage
