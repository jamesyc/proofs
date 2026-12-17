module
public import BHPT.PathCaseADegreeScale

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Coins Nibble Binary AtomDecomposition PathCase.PTilt PinMerge TerminalMoments
variable {g K w l N n A : Nat} {F : Family g} {W : Batch F} (S : Program W K w l N)
    {H : List (HubPlacement N g)} {b M : Rat} {P : LoadProfile N}

def p1GeometryCutoff (w K C j : Nat) (b M a : Rat) :=
  max (pathGeometryCutoff w K (natCeil (256*(M+b/2)/a)))
    (max (pathDegreeSparseCutoff C j (6*(M+b/2)) (a/64)) (natCeil (64/a)))

theorem whole_geometry_fee (L : RosterJointBook H n A b M P)
    (I : Input N) (Q : PathJointBook L I) (y : Fin N)
    (M1 : 1≤M+b/2) {D : AtomDecomposition W.family K}
    {limit : Fin g→Nat} (cost : D.Costed w N limit)
    (w0 : 0<w) (lower : ∀ i,l≤limit i)
    (guests : g≤2*N) (D₀ C j : Nat) (a : Rat) (a0 : 0<a)
    (lBig : natCeil (256*(M+b/2)/a)≤l)
    (exc : A*D₀≤2^(C*(N.log2.log2+1)^j))
    (large : p1GeometryCutoff w K C j b M a≤N) :
    1+6*(M+b/2)*((A*D₀:Nat):Rat)+
      (((W.ids.length+S.D.nonPinPriorPrice:Nat):Rat)+BulkBoard.linkCharge D)*
        (2*anchorSum (BulkBoard.pathFlux (L.law none) I y))/((N:Rat)*(N:Rat)) ≤ a*(N:Rat)/16 := by
  let G := natCeil (256*(M+b/2)/a)
  let X := pathDegreeSparseCutoff C j (6*(M+b/2)) (a/64)
  let T := natCeil (64/a)
  change max (pathGeometryCutoff w K G) (max X T)≤N at large
  have geom := S.physical_volume_geometry G w0 lBig (Nat.le_trans (Nat.le_max_left ..) large)
  have hX := Nat.le_trans (Nat.le_trans (Nat.le_max_left X T) (Nat.le_max_right ..)) large
  have hT := Nat.le_trans (Nat.le_trans (Nat.le_max_right X T) (Nat.le_max_right ..)) large
  have time := Rat.le_trans
    (natCeil_between (64/a) (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr a0)))).1
    (Rat.natCast_le_natCast.mpr hT)
  have room := Rat.mul_le_mul_of_nonneg_right time (Rat.le_of_lt a0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a0),Rat.mul_comm (N:Rat)] at room
  exact BulkBoard.path_geometry_small L I Q y M1 cost w0 l lower guests _ D₀ C j a a0
    lBig geom exc hX room

end BHPT.AtomPrep.Parity.Program
