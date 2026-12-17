module
public import BHPT.PhysicalLoadGeometry

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState BulkSnapshot Binary Expansion Decomp.Stage

namespace Price

variable {v g q t u j m d w A : Nat} {C α ρ F β ζ e δ τ : Rat}

def rowSlope (C : Rat) := 3+C^5*4+C

def linkSlope (ρ F β : Rat) :=
  3+ρ⁻¹*2*β+ρ⁻¹+ρ⁻¹*F+ρ⁻¹*F+F

def lampSlope (α ρ β : Rat) := 3+2*ρ⁻¹*β*2*α+2*α

def primarySlope (C ρ F : Rat) := 3+8*F*(C+ρ⁻¹)^2

def oldSlope (C α ρ F β : Rat) :=
  2*(6+288*gateCost C α ρ)+48*(2*(ρ⁻¹*α*C*C*linkSlope ρ F β))

def paintSlope (C α ρ F β : Rat) :=
  8*F+4*(F*α)+2*lampSlope α ρ β+2*primarySlope C ρ F+oldSlope C α ρ F β

theorem paint_nonneg (c0 : 0≤C) (α0 : 0≤α) (p : 0<ρ) (f0 : 0≤F) (b0 : 0≤β) :
    0≤paintSlope C α ρ F β := by
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have c := Rat.mul_nonneg (Rat.mul_nonneg p0 α0) c0
  have pF := Rat.mul_nonneg p0 f0
  have s := Rat.add_nonneg c0 p0
  have q : 0≤linkSlope ρ F β :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
      (Rat.add_nonneg (by decide) (Rat.mul_nonneg (Rat.mul_nonneg p0 (by decide)) b0))
      p0) pF) pF) f0
  have h : 0≤lampSlope α ρ β :=
    Rat.add_nonneg (Rat.add_nonneg (by decide) (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) p0) b0) (by decide)) α0))
      (Rat.mul_nonneg (by decide) α0)
  have y : 0≤primarySlope C ρ F :=
    Rat.add_nonneg (by decide) (Rat.mul_nonneg (Rat.mul_nonneg (by decide) f0) (Rat.pow_nonneg s))
  have g : 0≤gateCost C α ρ := Rat.mul_nonneg (Rat.mul_nonneg c0 α0) (Rat.pow_nonneg s)
  have old : 0≤oldSlope C α ρ F β :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) g)))
      (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.mul_nonneg c c0) q)))
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg (by decide) f0) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg f0 α0)))
    (Rat.mul_nonneg (by decide) h)) (Rat.mul_nonneg (by decide) y)) old

local notation "V" => (v:Rat)
local notation "R" => (1/((2^t:Nat):Rat))

theorem link_bound (p : 0<ρ) (f0 : 0≤F) (b0 : 0≤β)
    (ds : δ≤τ) (es : e≤τ) (zs : ζ≤τ)
    (quota : (q:Rat)/((2^t:Nat):Rat)≤τ)
    (guard : (j:Rat)/V≤τ) (blocked : (m:Rat)/V≤τ) :
    linkBill v q j m β F ζ R ρ δ e ≤ τ*linkSlope ρ F β := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have s := Rat.mul_le_mul_of_nonneg_left es (Rat.mul_nonneg (Rat.mul_nonneg inv
    (show (0:Rat)≤2 by decide)) b0)
  have u := Rat.mul_le_mul_of_nonneg_right quota inv
  have z := Rat.mul_le_mul_of_nonneg_right zs (Rat.mul_nonneg inv f0)
  have g := Rat.mul_le_mul_of_nonneg_right guard (Rat.mul_nonneg inv f0)
  have m := Rat.mul_le_mul_of_nonneg_right blocked f0
  unfold linkBill linkSlope
  simp only [Rat.div_def] at u g m ⊢
  grind only

theorem old_bound {fee : Rat} (c0 : 0≤C) (a0 : 0≤α) (p : 0<ρ)
    (ds : δ≤τ) (es : e≤τ) (fs : fee≤τ*linkSlope ρ F β) :
    oldToll C α ρ δ e fee≤τ*oldSlope C α ρ F β := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have g : 0≤gateCost C α ρ := Rat.mul_nonneg (Rat.mul_nonneg c0 a0)
    (Rat.pow_nonneg (Rat.add_nonneg c0 inv))
  have b := Rat.mul_le_mul_of_nonneg_left es g
  have f := Rat.mul_le_mul_of_nonneg_left fs
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg inv a0) c0) c0)
  unfold oldToll gateToll oldSlope
  grind only

theorem lamp_bound (v0 : 0<v) (few : g≤2*v) (p : 0<ρ) (a0 : 0≤α) (b0 : 0≤β)
    (ds : δ≤τ) (es : e≤τ) (e0 : 0≤e)
    (quota : (q:Rat)/((2^t:Nat):Rat)≤τ) :
    3*δ+(2*ρ⁻¹*β*((g:Rat)/V)*α)*e + R*((q:Rat)*((g:Rat)/V)*α)≤τ*lampSlope α ρ β := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_one] at h
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have z := Rat.mul_nonneg (Rat.mul_nonneg inv b0) a0
  have A := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg z e0)
  have B := Rat.mul_le_mul_of_nonneg_left es z
  have pos := Rat.mul_nonneg (Rat.natCast_nonneg (a:=q)) (Rat.le_of_lt
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (n:=t) (show 0<2 by decide)))))
  have C := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg pos a0)
  have D := Rat.mul_le_mul_of_nonneg_right quota a0
  unfold lampSlope
  simp only [Rat.div_def] at D ⊢
  grind only

theorem primary_bound (v0 : 0<v) (few : g≤2*v) (f0 : 0≤F)
    (c0 : 0≤C) (p : 0<ρ) (ds : δ≤τ) (es : e≤τ) (e0 : 0≤e) :
    3*δ+(g:Rat)*(2*(2*F/V*(C+ρ⁻¹)^2))*e ≤ τ*primarySlope C ρ F := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_one] at h
  have pos := Rat.mul_nonneg f0 (Rat.pow_nonneg (n:=2)
    (Rat.add_nonneg c0 (Rat.le_of_lt (Rat.inv_pos.mpr p))))
  have a := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg pos e0)
  have b := Rat.mul_le_mul_of_nonneg_right es pos
  unfold primarySlope
  simp only [Rat.div_def]
  grind only

theorem physical_sum {hub prim old : Rat} {a D : Nat}
    (v0 : 0<v) (few : g≤2*v) (f0 : 0≤F) (α0 : 0≤α)
    (z0 : 0≤ζ) (z1 : ζ≤1) (zs : ζ≤τ)
    (rare : ((a*D:Nat):Rat)/V≤τ)
    (lamps : hub≤τ*lampSlope α ρ β)
    (primary : prim≤τ*primarySlope C ρ F)
    (prior : old≤τ*oldSlope C α ρ F β) :
    ζ*((g:Rat)*V*(4*F))+(1+ζ)*(2*((a*D:Nat):Rat)*V*(F*α))+
      V^2*(2*hub+2*prim+old) ≤ V^2*(τ*paintSlope C α ρ F β) := by
  have n := Rat.natCast_pos.mpr v0
  have vn := Rat.le_of_lt n
  have v2 : 0≤V^2 := Rat.pow_nonneg vn
  have h := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  have p := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (Rat.mul_nonneg vn f0) z0)
  have q := Rat.mul_le_mul_of_nonneg_right zs (Rat.mul_nonneg v2 f0)
  have sa := Rat.mul_le_mul_of_nonneg_right rare vn
  rw [Rat.div_mul_cancel (Rat.ne_of_gt n)] at sa
  have t := Rat.mul_nonneg vn (Rat.mul_nonneg f0 α0)
  have ar := Rat.mul_le_mul_of_nonneg_right z1 (Rat.mul_nonneg (Rat.natCast_nonneg (a:=a*D)) t)
  have br := Rat.mul_le_mul_of_nonneg_right sa t
  have i := Rat.mul_le_mul_of_nonneg_left lamps v2
  have j := Rat.mul_le_mul_of_nonneg_left primary v2
  have k := Rat.mul_le_mul_of_nonneg_left prior v2
  unfold paintSlope
  grind only

end Price

variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {X : U.Scaffold v} {R : D.Expansion} (J : TipBook R X n)
    {c : Nat} {B : BulkPaint v g c} {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {q j m D₀ : Nat} {C α ρ δ e τ : Rat}

theorem physical_debit_scaled (few : g≤2*v) (c0 : 0≤C) (a0 : 0≤α) (p : 0<ρ)
    (z0 : 0≤M.ζ) (z1 : M.ζ≤1) (zs : M.ζ≤τ) (ds : δ≤τ) (es : e≤τ) (e0 : 0≤e)
    (rare : ((J.a*D₀:Nat):Rat)/(v:Rat)≤τ)
    (quota : (q:Rat)/((2^B.rounds:Nat):Rat)≤τ)
    (guard : (j:Rat)/(v:Rat)≤τ) (blocked : (m:Rat)/(v:Rat)≤τ) :
    X.physicalDebit J A M q j m C α ρ ρ δ e D₀ ≤
      (v:Rat)^2*(τ*Price.paintSlope C α ρ J.M (B.bank.scale*A.upper)) := by
  have f0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have b0 := Rat.mul_nonneg B.bank.scale_nonneg A.upper0
  have L := Price.link_bound p f0 b0 ds es zs quota guard blocked
  exact Price.physical_sum J.v0 few f0 a0 z0 z1 zs rare
    (Price.lamp_bound J.v0 few p a0 b0 ds es e0 quota)
    (Price.primary_bound J.v0 few f0 c0 p ds es e0)
    (Price.old_bound c0 a0 p ds es L)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
