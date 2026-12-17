module
public import BHPT.PathProgramPinToll
public import BHPT.PathCaseAOriginalRunRails
public import BHPT.PhysicalChargeStrict
public import BHPT.PhysicalGuardGeometry

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open BulkSnapshot AtomDecomposition AtomDecomposition.Scaffold Binary FamilyAnchorState NativeAnchorRun
variable {w K v D b E m r z l L H j pair c₀ : Nat} {τ β δ e factor ζ C : Rat}

private theorem raise_guard (R : GuardScale v w K D b E m r z) :
    GuardScale v w K (max D b) (max D b) E m r (2*z) := by
  have p := R.pos
  have d := R.degree
  have a := R.mask
  have t := Nat.pow_le_pow_right (n:=2) (by decide) (show z+1≤2*z by omega)
  rw [Nat.pow_succ] at t
  have u : 2^z≤2^(2*z) := by omega
  exact ⟨by omega,by omega,by omega,Nat.le_trans R.rare u,Nat.le_trans R.column u,
    Nat.le_trans R.hub u,Nat.le_trans R.rad (by omega)⟩

private theorem pay_growth {x y : Nat} (v0 : 0<v)
    (cost : (y:Rat)/(v:Rat)≤τ/4) (x3 : x≤4*y) :
    (x:Rat)/(v:Rat)≤τ := by
  have p := Rat.natCast_pos.mpr v0
  have u := Rat.natCast_le_natCast.mpr x3
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
  have row := Rat.mul_le_mul_of_nonneg_right cost (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at row
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind only

private theorem rail_raise :
    Program.pathRailWidth v w K l r D pair L L ≤ 2*railWidth v w K l r (max D b) pair L L := by
  have wd : 4*(hubQuota w K v+3)+7≤2*(4*(hubQuota w K v+1)+7) := by omega
  have s := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_max_left D b) 1) r
  have u := Nat.mul_le_mul wd s
  rw [Nat.mul_assoc] at u
  unfold Program.pathRailWidth railWidth
  omega

structure PathWidths (v w K l D b E m r pair L : Nat) (τ : Rat) : Prop where
  masks : ((pathSkeleton w K v+(D+1)^r+3*pathOld w K v m:Nat):Rat)/(v:Rat)≤τ
  radius : ((3*pathPanel D b r:Nat):Rat)/(v:Rat)≤τ
  old : ((pathOld w K v m):Rat)/(v:Rat)≤τ
  rare : ((E*D:Nat):Rat)/(v:Rat)≤τ
  unit : 1/(v:Rat)≤τ
  rail : (Program.pathRailWidth v w K l r D pair (thinLoad v L) (thinLoad v L):Rat)/(v:Rat)≤τ

def pathWidthCutoff (H j L : Nat) (τ : Rat) :=
  bulkGuardCutoff (8*(2*H)^2) (2*j) L (τ/4)

theorem path_widths (τ0 : 0<τ) (fac0 : 0≤factor) (ζ0 : 0<ζ)
    (h : thinFactor (τ/4) factor ζ≤L) (wide : L≤v) (l0 : 0<l) (high : 10*L*L≤w)
    (R : GuardScale v w K D b E m r (H*(v.log2.log2+1)^j))
    (large : pathWidthCutoff H j L τ≤v) (pair : Nat) :
    PathWidths v w K l D b E m r pair L τ ∧
    factor*((thinLoad v L+thinLoad v L:Nat):Rat)≤ζ/8*(v:Rat) := by
  have a : 0<τ/4 := by grind only
  have p := (thin_factor_spec a fac0 ζ0 h).1
  have v0 := Nat.lt_of_lt_of_le p wide
  have S := raise_guard R
  rw [←Nat.mul_assoc] at S
  obtain ⟨f,masks,rad,old,rare,unit,_⟩ := paid_guard_parts (H:=2*H) (j:=j) v0 p a S large
  obtain ⟨rail,host⟩ := thin_host_fees a fac0 ζ0 h wide l0 high f pair
  have sk : pathSkeleton w K v≤3*skeletonPerGuest v w K := by
    unfold pathSkeleton skeletonPerGuest;omega
  have edge := Nat.mul_le_mul_left m sk
  rw [Nat.mul_left_comm m 3] at edge
  have d := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_max_left D b) 1) r
  have e := Nat.mul_le_mul_left E (Nat.le_max_left D b)
  refine ⟨⟨pay_growth v0 masks ?_,pay_growth v0 rad ?_,pay_growth v0 old ?_,
     pay_growth v0 rare ?_,?_,pay_growth v0 rail ?_⟩,host⟩
  · unfold pathOld;omega
  · unfold pathPanel;omega
  · unfold pathOld;omega
  · omega
  · grind only
  · exact Nat.le_trans rail_raise (Nat.mul_le_mul_right _ (by decide))

theorem PathWidths.three (T : PathWidths v w K l D b E m r pair L τ)
    (c0 : 0≤C) (ds : δ≤τ) (es : e≤τ) :
    threeError v C δ e (pathSkeleton w K v+(D+1)^r) (pathOld w K v m)≤τ*Price.rowSlope C :=
  Price.three_bound c0 ds es T.masks

theorem PathWidths.loss (T : PathWidths v w K l D b E m r pair L τ)
    (v0 : 0<v) (c0 : 0≤C) (cap : τ*Price.rowCap C≤1/2) :
    rowLoss v (Program.pathRailWidth v w K l r D pair (thinLoad v L) (thinLoad v L)) C
      (τ*Price.rowSlope C) ≤ (v:Rat)/2 := by
  have bound := Price.row_bound v0 c0 (show τ*Price.rowSlope C≤τ*Price.rowSlope C from Rat.le_refl) T.rail
  have t := Rat.mul_le_mul_of_nonneg_left cap (Rat.natCast_nonneg (a:=v))
  apply Rat.le_trans bound
  simpa only [Rat.div_def,Rat.one_mul] using t

end BHPT.AtomPrep.Parity
