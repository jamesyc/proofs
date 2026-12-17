module
public import BHPT.PathProgramRates
public import BHPT.PathCaseAWorkingWriters
public import BHPT.PathCaseAParentPreDraw

@[expose] public section

/-! Host-independent allowance for the signed path correction.  The second
    protection denominator is chosen *before* any host, roster, or tip law. -/
namespace BHPT.AtomPrep.Parity
open Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open PTilt PathTiltEnvelope
variable {g n c d h v : Nat}

def pathTiltSeed (c : Nat) :=
  natCeil ((2*(primaryMax c+1)+4)/((primaryMin c/2)*(primaryMin c/32)))

theorem path_tilt_room (U : Orders c d h) (c0 : 0<c) (large : U.threshold≤n)
    (fine : pathTiltSeed c≤h) :
    pathRatio U n*(2*(primaryMax c+1)+4)≤(primaryMin c/2)*(primaryMin c/32) := by
  obtain ⟨d0,_,m⟩ := (primary_floor_ranges c0).2.2.2.2
  let x := 2*(primaryMax c+1)+4
  let y := (primaryMin c/2)*(primaryMin c/32)
  have y0 : 0<y := Rat.mul_pos (Rat.mul_pos d0 (Rat.inv_pos.mpr (by decide))) (Rat.mul_pos d0 (Rat.inv_pos.mpr (by decide)))
  have x0 : 0<x := by unfold x; grind only
  have f := Rat.le_trans
    (natCeil_between (x/y) (Rat.le_of_lt (Rat.mul_pos x0 (Rat.inv_pos.mpr y0)))).1
    (Rat.natCast_le_natCast.mpr fine)
  have a := Rat.mul_le_mul_of_nonneg_right f (Rat.le_of_lt y0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt y0)] at a
  have b := (U.protection large).2.2.2
  have b' : h*U.pathEdges n < hostBudget n :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)) b
  have e := Rat.natCast_le_natCast.mpr (Nat.le_of_lt b')
  rw [Rat.natCast_mul] at e
  have u := Rat.mul_le_mul_of_nonneg_right a (Rat.natCast_nonneg (a:=U.pathEdges n))
  have r := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt y0)
  have hp := Rat.natCast_pos.mpr (show 0<hostBudget n by omega)
  change (U.pathEdges n:Rat)/(hostBudget n:Rat)*x≤y
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.mul_assoc, Rat.mul_comm x,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind only

set_option maxHeartbeats 1000000 in
theorem path_tilt_budget (I : Input v) {L D : Rat} (lp : 0≤L) (p : 0<D) (q : D≤1)
    (s : D/2≤I.normal) (smallL : I.LMass≤I.endMass)
    (e : I.endMass≤I.pathMass)
    (budget : I.pathMass*(2*L+4)≤(D/2)*(D/32)) :
    shiftBound I L I.endMass≤D/32 ∧
    jointBound I L I.endMass+2*shiftBound I L I.endMass≤D/2 := by
  have m := I.LMass_nonneg
  have u := I.normal_pos
  have y := Rat.mul_le_mul_of_nonneg_right (show I.pathMass+I.endMass≤2*I.pathMass by grind only) lp
  have k : 0<D/32 := Rat.mul_pos p (Rat.inv_pos.mpr (by decide))
  have a : shiftBound I L I.endMass≤D/32 := by
    have d : 0<I.normal+I.LMass := by grind only
    have w := Rat.mul_le_mul_of_nonneg_right (show D/2≤I.normal+I.LMass by grind only)
      (Rat.le_of_lt k)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [shiftBound,Rat.div_mul_cancel (Rat.ne_of_gt d)]
    grind only
  have l := Rat.mul_le_mul_of_nonneg_left
    (show 2*shiftBound I L I.endMass≤1 by simp only [Rat.div_def] at a; grind only) m
  have f : jointBound I L I.endMass≤D/32 := by
    have w := Rat.mul_le_mul_of_nonneg_right s (Rat.le_of_lt k)
    apply Rat.le_of_mul_le_mul_right _ u
    rw [jointBound,Rat.div_mul_cancel (Rat.ne_of_gt u)]
    grind only
  refine ⟨a,?_⟩
  simp only [Rat.div_def] at a f ⊢
  grind only


private theorem fraction_margin {z t : Nat} (c0 : 0<c) (t0 : 0<t) (hs : t≤162*c*z) :
    primaryMin c≤(z:Rat)/(t:Rat) := by
  obtain ⟨p,m,_⟩ := primary_floor_ranges c0
  have k := Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt p)
  have f : primaryMin c ≤ primaryFloor c := by
    unfold primaryMin
    simp only [Rat.div_def]
    grind only
  have cp := Rat.natCast_pos.mpr c0
  have tp := Rat.natCast_pos.mpr t0
  have h := Rat.natCast_le_natCast.mpr hs
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at h
  have q : (0:Rat)<1296*(c:Rat) := Rat.mul_pos (by decide) cp
  apply Rat.le_trans f
  apply Rat.le_of_mul_le_mul_right _ tp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt tp),primaryFloor]
  apply Rat.le_of_mul_le_mul_left _ q
  rw [←Rat.mul_assoc,Rat.mul_comm (1296*(c:Rat)),Rat.div_mul_cancel (Rat.ne_of_gt q)]
  grind only

namespace PathOpening
open Decomp
variable {k w K l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {G ζ ε π : Rat} (A : PathOpening U P n w K l k G ζ ε π)
     (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F P)

theorem stock_lower (c0 : 0<c) :
    primaryMin c ≤ Volume.fraction (n:=n) (A.volume s stock).unpinned :=
  fraction_margin c0 (A.volume s stock).positive (A.S.margin s P A.high stock)

theorem tilt_space (c0 : 0<c) (fine : pathTiltSeed c≤h)
    (T : EdgeLaw (hostOrder n)) (parents : ParentLaws A.C (hostOrder n)) :
    let I := (A.volume s stock).input T parents
    shiftBound I (primaryMax c+1) I.endMass≤primaryMin c/32 ∧
    jointBound I (primaryMax c+1) I.endMass+2*shiftBound I (primaryMax c+1) I.endMass≤primaryMin c/2 := by
  dsimp only
  obtain ⟨p,q,m⟩ := (primary_floor_ranges c0).2.2.2.2
  let V := A.volume s stock
  apply path_tilt_budget _ (by grind only) p q _ (V.small_L T parents)
  · have tips : tipsDue A.C≤debit A.C := by
      obtain ⟨u,z⟩ := Deck.Quotas.counts A.deck A.counts
      rw [u,z,Groups.paths,Groups.supply]
      omega
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr tips)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr V.positive)))
  · rw [A.path_mass s stock]
    exact path_tilt_room U c0 A.big fine
  · have a := Rat.le_trans (A.stock_lower s stock c0) (V.normal_half T parents)
    simp only [Rat.div_def]
    grind only

end PathOpening
end BHPT.AtomPrep.Parity
