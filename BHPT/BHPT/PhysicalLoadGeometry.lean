module
public import BHPT.PhysicalOrderedFees

@[expose] public section

/-! Choose a single true host threshold and link charge with the
structural scale fixed before K. The threshold is a count, not an
asymptotic placeholder or a bound evaluated after allocation. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion

variable {v w K l L r D pair c₀ : Nat}

def thinLoad (v L : Nat) := v/L+1

theorem thin_bounds (p : 0<L) (wide : L≤v) :
    0<thinLoad v L ∧ v≤L*thinLoad v L ∧ thinLoad v L*L≤2*v := by
  have d := Nat.div_add_mod v L
  have a := Nat.mod_lt v p
  rw [thinLoad,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_comm (v/L)]
  exact ⟨Nat.succ_pos _,by omega,by omega⟩

theorem light_charge (p : 0<L) (lg : L≤logPower v) (sc : AnchorScale w K v) :
    topCut w K v+1≤thinLoad v L :=
  Nat.succ_le_succ ((Nat.le_div_iff_mul_le p).mpr
    (Nat.le_trans (Nat.mul_le_mul_left _ lg) sc.sparse))

theorem thin_afford (p : 0<L) (wide : L≤v) (rich : (8+loadMultiple c₀)*L≤w) :
    (8+loadMultiple c₀)*v≤w*(thinLoad v L+thinLoad v L) := by
  have price := Nat.mul_le_mul_left (8+loadMultiple c₀) (thin_bounds p wide).2.1
  rw [←Nat.mul_assoc] at price
  exact Nat.le_trans price (Nat.mul_le_mul rich (Nat.le_add_right _ _))

private theorem rail_fresh_cost (p : 0<L) (l0 : 0<l) (high : 10*L*L≤w) :
    freshWidth v w l*(10*L*L)≤v ∧ freshWidth v w l*L≤v := by
  have cost : 10*L*L≤8*w*l :=
    Nat.le_trans high (Nat.le_trans (Nat.le_mul_of_pos_left w (by decide)) (Nat.le_mul_of_pos_right _ l0))
  have low : L≤10*L*L := Nat.le_mul_of_pos_left L (Nat.mul_pos (by decide) p)
  have t := Nat.le_trans (Nat.mul_le_mul_left (freshWidth v w l) cost) (Nat.div_mul_le_self v (8*w*l))
  exact ⟨t,Nat.le_trans (Nat.mul_le_mul_left _ low) t⟩

private theorem rail_host_cost (p : 0<L) (wide : L≤v) (l0 : 0<l) (high : 10*L*L≤w) :
    railHosts v w l (thinLoad v L)*L≤2*v := by
  let T := thinLoad v L
  let n := 2*v*(5*freshWidth v w l)
  let a := n/T
  have hit : a*T≤n := Nat.div_mul_le_self n T
  have tt := thin_bounds p wide
  have main : (a*L)*T≤v*T := by
    calc
      _ = a*T*L := by ac_rfl
      _ ≤ n*L := Nat.mul_le_mul_right L hit
      _ ≤ (T*L)*(freshWidth v w l*(10*L)) := by
        have k := Nat.mul_le_mul_right (freshWidth v w l*(10*L)) tt.2.1
        unfold n T
        rw [Nat.mul_comm (thinLoad v L) L]
        exact Nat.le_trans (by grind only) k
      _ = T*(freshWidth v w l*(10*L*L)) := by ac_rfl
      _ ≤ T*v := Nat.mul_le_mul_left _ (rail_fresh_cost p l0 high).1
      _ = v*T := Nat.mul_comm ..
  have ok : a*L≤v := Nat.le_of_mul_le_mul_right main tt.1
  change (a+1)*L≤2*v
  rw [Nat.add_mul,Nat.one_mul]
  omega

def railFence (v w K D r : Nat) :=
  (4*(hubQuota w K v+1)+7)*(D+1)^r

theorem thin_rail_width (p : 0<L) (wide : L≤v) (l0 : 0<l) (high : 10*L*L≤w)
    (fence : railFence v w K D r*L≤v) (pair : Nat) :
    railWidth v w K l r D pair (thinLoad v L) (thinLoad v L)*L≤22*v := by
  have host := rail_host_cost p wide l0 high
  have fresh := (rail_fresh_cost (v:=v) p l0 high).2
  let T := thinLoad v L
  have cap : T*L≤2*v := (thin_bounds p wide).2.2
  have both : (T+T)*L≤4*v := by rw [Nat.add_mul];omega
  have pairPrice : railPairs pair T T*L≤5*v := by
    unfold railPairs
    rw [Nat.add_mul,Nat.one_mul]
    have a := Nat.mul_le_mul_right L (Nat.div_le_self (T+T) pair)
    omega
  change (freshWidth v w l+railFence v w K D r+
    2*railPairs pair T T+2*(T+T)+railHosts v w l T)*L≤22*v
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,
      Nat.mul_assoc 2 (railPairs pair T T),Nat.mul_assoc 2 (T+T)]
  change railHosts v w l T*L≤2*v at host
  omega

open TerminalMoments
variable {τ factor ζ : Rat}

/-- A finite structural host divisor, chosen before w and K. -/
def thinFactor (τ factor ζ : Rat) : Nat :=
  max (natCeil (22/τ)) (natCeil (32*factor/ζ))+1

theorem thin_factor_spec (τ0 : 0<τ) (fac0 : 0≤factor) (ζ0 : 0<ζ)
    (h : thinFactor τ factor ζ≤L) :
    0<L ∧ 22≤τ*(L:Rat) ∧ 32*factor≤ζ*(L:Rat) := by
  unfold thinFactor at h
  have x := (natCeil_between (22/τ) (Rat.mul_nonneg (by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr τ0)))).1
  have y := (natCeil_between (32*factor/ζ) (Rat.mul_nonneg (Rat.mul_nonneg (by decide) fac0)
    (Rat.le_of_lt (Rat.inv_pos.mpr ζ0)))).1
  have u : 22/τ≤(L:Rat) := Rat.le_trans x (Rat.natCast_le_natCast.mpr (by omega))
  have z : 32*factor/ζ≤(L:Rat) := Rat.le_trans y (Rat.natCast_le_natCast.mpr (by omega))
  have one := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt τ0)
  have two := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt ζ0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt τ0),Rat.mul_comm] at one
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ζ0),Rat.mul_comm (L:Rat)] at two
  exact ⟨by omega,one,two⟩

theorem thin_host_fees (τ0 : 0<τ) (fac0 : 0≤factor) (ζ0 : 0<ζ)
    (h : thinFactor τ factor ζ≤L) (wide : L≤v) (l0 : 0<l) (high : 10*L*L≤w)
    (fence : railFence v w K D r*L≤v) (pair : Nat) :
    (railWidth v w K l r D pair (thinLoad v L) (thinLoad v L):Rat)/(v:Rat)≤τ ∧
    factor*((thinLoad v L+thinLoad v L:Nat):Rat)≤ζ/8*(v:Rat) := by
  obtain ⟨p,rail,link⟩ := thin_factor_spec τ0 fac0 ζ0 h
  have pos := Rat.natCast_pos.mpr p
  have vpos := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le p wide)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ vpos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt vpos)]
    apply Rat.le_of_mul_le_mul_right _ pos
    have n := Rat.natCast_le_natCast.mpr (thin_rail_width p wide l0 high fence pair)
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at n
    have u := Rat.mul_le_mul_of_nonneg_right rail (Rat.le_of_lt vpos)
    exact Rat.le_trans n (Rat.le_trans u (by rw [Rat.mul_assoc,Rat.mul_comm (L:Rat),←Rat.mul_assoc];exact Rat.le_refl))
  apply Rat.le_of_mul_le_mul_right _ pos
  have up := Rat.natCast_le_natCast.mpr (thin_bounds p wide).2.2
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at up
  have T := Rat.mul_le_mul_of_nonneg_left up fac0
  have U := Rat.mul_le_mul_of_nonneg_right link (Rat.le_of_lt vpos)
  rw [Rat.natCast_add,Rat.div_def]
  grind only

variable {C α ρ δ e μ ε z b err : Rat} {j m b₀ : Nat}
local notation "A" => (8+loadMultiple c₀+loadMultiple c₀)
local notation "tick" => bankTick C α ρ ζ A
local notation "draw" => drawTick C α ρ μ ζ A K
local notation "shadow" => ((D+1)^r+(b₀+2*(D+1)^r))
local notation "load" => thinLoad v L
local notation "rail" => railWidth v w K l r D pair load load

theorem fixed_geometry_precision (c0 : 0≤C) (a1 : 1≤α) (ρ0 : 0<ρ) (m0 : 0<μ) (ζ0 : 0<ζ)
    (δ0 : 0≤δ) (e0 : 0≤e) (z0 : 0≤z) (b0 : 0≤b) (err0 : 0≤err)
    (h : thinFactor tick (linkFactor α ρ μ) ζ≤L)
    (rich : (8+loadMultiple c₀)*L≤w) (high : 10*L*L≤w)
    (w0 : slotStructuralTariff α ρ μ (BulkBoard.edgePrecision ζ α ρ A/2)≤w)
    (wide : L≤v) (l0 : 0<l) (lg : L≤logPower v) (sc : AnchorScale w K v)
    (δs : δ≤draw) (es : e≤draw) (εs : ε≤draw)
    (zs : z≤tick) (bs : b≤tick) (errs : err≤tick)
    (stat : ((j+3*m:Nat):Rat)/(v:Rat)≤tick)
    (fence : railFence v w K D r*L≤v)
    (ban : ((3*shadow:Nat):Rat)/(v:Rat)≤tick) :
    0<load ∧ (8+loadMultiple c₀)*v≤w*(load+load) ∧
    topCut w K v+1≤load ∧ (rail:Rat)/(v:Rat)≤tick ∧
    BulkBoard.EdgePrecision w v K A (load+load) α ρ μ ζ δ e ε
      (signedToll v rail j m D b₀ r C α δ e (2*C^4/(v:Rat)) z b err) := by
  have a0 := Rat.le_trans (by decide : (0:Rat)≤1) a1
  have f0 : 0≤linkFactor α ρ μ :=
    Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (Rat.pow_nonneg a0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos ρ0)))) (by decide)) (Rat.le_of_lt (Rat.inv_pos.mpr m0))
  have t0 := bank_tick_pos c0 a1 ρ0 ζ0 A
  have p := (thin_factor_spec t0 f0 ζ0 h).1
  obtain ⟨width,links⟩ := thin_host_fees t0 f0 ζ0 h wide l0 high fence pair
  exact ⟨(thin_bounds p wide).1,thin_afford p wide rich,light_charge p lg sc,width,
    precision_of_ticks (Nat.lt_of_lt_of_le p wide) c0 a1 ρ0 m0 ζ0 δ0 e0 z0 b0 err0 w0
      δs es εs zs bs errs stat width ban links⟩

end BHPT.AtomPrep.Decomp.Stage
