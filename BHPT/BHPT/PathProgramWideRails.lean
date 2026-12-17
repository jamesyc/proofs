module
public import BHPT.PathProgramNativeCuts
public import BHPT.PathProgramWideColumns
public import BHPT.PhysicalWideRelease
public import BHPT.PhysicalPrimaryGeometry

@[expose] public section

/-! The one-step source mask may have linear width. Its rate is
bounded through the roster-load prepaint column, not by multiplying a
small-mask bound by its number of sites. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun SmallMenu
variable {g n c d h w K k l χ : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ τ u εb : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤(hostOrder n).log2)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "r" => A.X.bound.radius
local notation "Charge" => (pathFreshScale c a)
local notation "Qw" => (priorVarianceCap c)
local notation "Qp" => (pathSamplerCost c)
variable {L pair : Nat} (R : A.NativeRails (a:=a) (G:=G) L pair u τ εb)
local notation "Cap" => (thinLoad N L)
local notation "Size" => (longMenu N L)
local notation "Chart" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "prob" => (2*Chart^4/(N:Rat))

structure WideRails (L χ : Nat) (a τ : Rat) : Prop where
  screen : Screen N (longMenu N L) χ
  mesh : 4*(longMenu N L)*Qw≤blockSize N χ
  mask : 4*2^χ*(longMenu N L)*(pathFreshScale c a)≤N
  expense : (wideCost N (longMenu N L) χ:Rat)≤τ*((N:Rat)*(N:Rat))
  width : (D₀+1)^r+(thinLoad N L+thinLoad N L)+(thinLoad N L+thinLoad N L)≤longMenu N L

include R in
theorem native_wide_rails (χ5 : 5≤χ) (room : 14*2^(2*χ)≤N) (vL : L≤N)
    (size : 10*screenFactor χ Charge Qw≤L) (cost : (2617:Rat)≤τ*(2:Rat)^χ)
    (ball : (D₀+1)^r*L≤N) : A.WideRails L χ a τ := by
  obtain ⟨screen,mesh,mask,sl⟩ := screen_billed χ5 room (capture_tall R.Lpos vL size)
  have C := Rat.natCast_le_natCast.mpr (wide_scaled N Size χ screen sl)
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,Rat.natCast_mul,
    Rat.natCast_mul,Rat.natCast_ofNat] at C
  refine ⟨screen,mesh,mask,?_,capture_room R.Lpos ball⟩
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (by decide : (0:Rat)<2) (n:=χ))
  apply Rat.le_trans C
  have f := Rat.mul_le_mul_of_nonneg_right cost
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=N)) (Rat.natCast_nonneg (a:=N)))
  grind only

variable (M : BulkSelection (A.offer c0 B T))
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Offer" => (A.offer c0 B T)
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))
local notation "Fee" => (A.native_wide_fee s l0)
variable (d1 : δ≤1) (e1 : A.Z.loss≤1)
    (read : ∀ y∈A.priorWideTariffColumns s l0 c0 B T,y.Read
      (T.bulkPaint A.Z.steps B.scale) M.d M.k M.ω M.σ δ A.Z.loss)
    (S₀ : A.WideRails L χ a τ)
local notation "weight" => (A.S.D.tariff [Hop.both])
noncomputable def nativeWideOld :=
  A.X.widePinAlarms (Bank) (Nat.succ_pos _) Fee
    (A.native_wide_drift s l0 c0 B T prices M d1 e1 read) S₀.mesh

theorem native_wide_old_room :
    ((A.nativeWideOld s c0 B T prices l0 M d1 e1 read S₀).map PinSample.Alarm.cost).sum≤1/64 :=
  Rat.le_of_lt (A.X.wide_pin_cost (Bank) (Nat.succ_pos _) Fee
    (A.native_wide_drift s l0 c0 B T prices M d1 e1 read) S₀.mesh S₀.screen)

end BHPT.AtomPrep.Parity.PathOpening
