module
public import BHPT.PathCaseADegreeFinitePaint
public import BHPT.PathProgramWindowMesh

@[expose] public section

/-! The complete screen invoice is quadratic in the host order. It is
divided by the order exactly once; only the radius/column part is a
linear host bound. Treating the screen invoice as polylogarithmic
would not be a valid specialization of the earlier sparse estimate. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

theorem path_paint_from_screen (A : U.Scaffold v) (m W : Nat)
    (d s sourceFee slotRate a τ T : Rat) (a0 : 0<a) (sp : 0<s)
    (v0 : 0<v) (few : g≤2*v) (W0 : 0<W) (weight : 80/a≤(W:Rat))
    (role0 : 0≤B.pathRoleError)
    (ticket : B.floor⁻¹*(B.floor⁻¹*B.amp)≤T)
    (d0 : 0≤d) (smallD : d≤(a/160)*(v:Rat))
    (smallSrc : sourceFee≤(a/80)*(v:Rat))
    (smallErr : slotRate+18*B.pathRoleError≤a/80)
    (cap : (m:Rat)≤τ*((v:Rat)*(v:Rat)))
    (radius : (((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat)≤τ*(v:Rat))
    (absorb : τ*pathPaintSparseCap T s≤a/80) :
    B.pathPaintBudget A m W d s sourceFee slotRate≤a*(v:Rat)/16 := by
  let N : Rat := v
  let q : Rat := (((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat)
  let h := B.floor⁻¹*(B.floor⁻¹*B.amp)
  have p : 0<N := Rat.natCast_pos.mpr v0
  have p0 := Rat.le_of_lt p
  have n2 := Rat.mul_nonneg p0 p0
  have hs := Rat.le_of_lt (Rat.inv_pos.mpr sp)
  have h0 : 0≤h := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive))
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)) (Rat.le_trans (by decide) B.window.constant))
  have T0 := Rat.le_trans h0 ticket
  have x : h*((2*m:Nat):Rat)≤2*T*τ*(N*N) := by
    have z := Rat.mul_le_mul_of_nonneg_right ticket (Rat.natCast_nonneg (a:=2*m))
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at z
    have y := Rat.mul_le_mul_of_nonneg_left cap (Rat.mul_nonneg (by decide : (0:Rat)≤2) T0)
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using (show h*(2*(m:Rat))≤_ by grind only)
  have y : s⁻¹*((3*m:Nat)+(3*N)*q)≤6*s⁻¹*τ*(N*N) := by
    have A₀ := Rat.mul_le_mul_of_nonneg_left cap (by decide : (0:Rat)≤3)
    have Q₀ := Rat.mul_le_mul_of_nonneg_left radius (Rat.mul_nonneg (by decide : (0:Rat)≤3) p0)
    have z := Rat.mul_le_mul_of_nonneg_left (rat_add_le A₀ Q₀) hs
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    change q≤τ*N at radius
    grind only
  have om : h*((2*m:Nat):Rat)+s⁻¹*((3*m:Nat)+(3*N)*q)≤(a/80)*(N*N) := by
    have z := rat_add_le x y
    have c := Rat.mul_le_mul_of_nonneg_right absorb n2
    unfold pathPaintSparseCap at c
    grind only
  have WG := Rat.mul_le_mul_of_nonneg_right weight (Rat.le_of_lt a0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a0)] at WG
  have W' : N/(W:Rat)≤(a/80)*N := by
    have pW := Rat.natCast_pos.mpr W0
    apply Rat.le_of_mul_le_mul_right _ pW
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pW)]
    have W'' := Rat.mul_le_mul_of_nonneg_right WG
      (Rat.mul_nonneg p0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<80))))
    have c := Rat.mul_inv_cancel (80:Rat) (by decide)
    simp only [Rat.div_def]
    grind only
  have gp : (g:Rat)≤2*N := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr few
  have hd := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right gp d0)
    (Rat.mul_le_mul_of_nonneg_left smallD (Rat.mul_nonneg (by decide : (0:Rat)≤2) p0))
  have hr := Rat.mul_le_mul_of_nonneg_right gp
    (Rat.mul_nonneg role0 (Rat.mul_nonneg (by decide : (0:Rat)≤3) p0))
  have hs := Rat.mul_le_mul_of_nonneg_right smallErr n2
  have s' := Rat.mul_le_mul_of_nonneg_right smallSrc p0
  have w' := Rat.mul_le_mul_of_nonneg_right W' p0
  change sourceFee+N/(W:Rat)+(slotRate+12*B.pathRoleError)*N + _ ≤ a*N/16
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  change _ + ((g:Rat)*d+h*(2*m:Nat)+B.pathRoleError*((g:Rat)*(3*N))+
     s⁻¹*((3*m:Nat)+(3*N)*q)) ≤ a*N/16*N
  have comb := rat_add_le (rat_add_le s' w') (rat_add_le hd om)
  simp only [Rat.div_def] at hd hr hs s' w' om comb ⊢
  grind only
end BHPT.AtomPrep.PinMerge.BulkBoard
