module
public import BHPT.PathCaseADegreePaintJoin
public import BHPT.PathCaseADegreeFinite

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

def pathPaintSparseCap (T s : Rat) : Rat := 2*T+6*s⁻¹

/-- A crude admissible numerical budget. All linear and site-size
independent terms are chosen first; the finite cutoff only handles the
complete sparse-column cost, not an arbitrary favorable slice. -/
theorem path_paint_bound_finite (A : U.Scaffold v) (m W : Nat)
    (d s sourceFee slotRate a T : Rat) (a0 : 0<a) (sp : 0<s)
    (v0 : 0<v) (few : g≤2*v) (W0 : 0<W) (weight : 80/a≤(W:Rat))
    (role0 : 0≤B.pathRoleError)
    (ticket : B.floor⁻¹*(B.floor⁻¹*B.amp)≤T)
    (d0 : 0≤d) (smallD : d≤(a/160)*(v:Rat))
    (smallSrc : sourceFee≤(a/80)*(v:Rat))
    (smallErr : slotRate+18*B.pathRoleError≤a/80)
    (q : Nat) (count : m+((A.bound.fixedDegree+1)^B.reach+A.columnCap)≤q)
    (C j : Nat) (small : q≤2^(C*(v.log2.log2+1)^j))
    (big : pathDegreeSparseCutoff C j (pathPaintSparseCap T s) (a/80)≤v) :
    B.pathPaintBudget A m W d s sourceFee slotRate≤a*(v:Rat)/16 := by
  let N : Rat := v
  let D₀ := ((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat)
  let t := B.floor⁻¹*(B.floor⁻¹*B.amp)
  have p : 0<N := Rat.natCast_pos.mpr v0
  have n1 : 1≤N := by exact Rat.natCast_le_natCast.mpr v0
  have np := Rat.le_of_lt p
  have sp' := Rat.le_of_lt (Rat.inv_pos.mpr sp)
  have a80 := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<80))
  have t0 : 0≤t := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive))
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)) (Rat.le_trans (by decide) B.window.constant))
  have T0 : 0≤T := Rat.le_trans t0 ticket
  have cap0 : 0≤pathPaintSparseCap T s := Rat.add_nonneg (Rat.mul_nonneg (by decide) T0)
    (Rat.mul_nonneg (by decide) sp')
  have q' := path_degree_sparse_fee C j cap0 a80 big small
  have m' := Rat.natCast_le_natCast.mpr count
  rw [Rat.natCast_add] at m'
  have sparse := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right m' cap0) q'
  have WG := Rat.mul_le_mul_of_nonneg_right weight (Rat.le_of_lt a0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a0)] at WG
  have W' : N/(W:Rat)≤(a/80)*N := by
    have pW := Rat.natCast_pos.mpr W0
    apply Rat.le_of_mul_le_mul_right _ pW
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pW)]
    have W'' := Rat.mul_le_mul_of_nonneg_right WG
      (Rat.mul_nonneg np (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<80))))
    have c := Rat.mul_inv_cancel (80:Rat) (by decide)
    simp only [Rat.div_def]
    grind only
  have few' := Rat.natCast_le_natCast.mpr few
  change (g:Rat)≤((2*v:Nat):Rat) at few'
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at few'
  have hD := Rat.mul_le_mul_of_nonneg_right few' d0
  have hd := Rat.mul_le_mul_of_nonneg_left smallD (Rat.mul_nonneg (by decide : (0:Rat)≤2) np)
  have hr := Rat.mul_le_mul_of_nonneg_right few' (Rat.mul_nonneg role0 (Rat.mul_nonneg (by decide : (0:Rat)≤3) np))
  have hs := Rat.mul_le_mul_of_nonneg_right smallErr np
  have hT := Rat.mul_le_mul_of_nonneg_right ticket (Rat.natCast_nonneg (a:=2*m))
  let x : Rat := 2*T*(m:Rat)+3*s⁻¹*(m:Rat)+3*s⁻¹*(D₀:Rat)
  have x0 : 0≤x := by
    change 0≤2*T*(m:Rat)+3*s⁻¹*(m:Rat)+3*s⁻¹*(D₀:Rat)
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) T0) Rat.natCast_nonneg)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) sp') Rat.natCast_nonneg))
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) sp') Rat.natCast_nonneg)
  have xcap : x≤((m:Rat)+(D₀:Rat))*pathPaintSparseCap T s := by
    unfold x pathPaintSparseCap
    have b := Rat.mul_nonneg T0 (Rat.natCast_nonneg (a:=D₀))
    have c := Rat.mul_nonneg sp' (Rat.natCast_nonneg (a:=m))
    have d' := Rat.mul_nonneg sp' (Rat.natCast_nonneg (a:=D₀))
    grind only
  have xN := Rat.mul_le_mul_of_nonneg_left n1 x0
  rw [Rat.mul_one] at xN
  have k₀ := Rat.mul_nonneg sp' (Rat.natCast_nonneg (a:=D₀))
  change ((m:Rat)+(D₀:Rat))*pathPaintSparseCap T s≤(a/80)*N at sparse
  have charge0 : 0≤2*T*(m:Rat)+3*s⁻¹*(m:Rat) :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) T0) Rat.natCast_nonneg)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) sp') Rat.natCast_nonneg)
  have charge := Rat.mul_le_mul_of_nonneg_left n1 charge0
  rw [Rat.mul_one] at charge
  change 2*T*(m:Rat)+3*s⁻¹*(m:Rat)≤(2*T*(m:Rat)+3*s⁻¹*(m:Rat))*N at charge
  have source' : sourceFee*N≤(a/80)*N*N := Rat.mul_le_mul_of_nonneg_right smallSrc np
  have widen' : (N/(W:Rat))*N≤(a/80)*N*N := Rat.mul_le_mul_of_nonneg_right W' np
  have drift' : (slotRate+18*B.pathRoleError)*N*N≤(a/80)*N*N := Rat.mul_le_mul_of_nonneg_right hs np
  have error' : (g:Rat)*d≤(a/80)*N*N := by
    calc
      _ ≤ (2*N)*d := hD
      _ ≤ (2*N)*((a/160)*N) := hd
      _ = (a/80)*N*N := by simp only [Rat.div_def]; grind only
  have om : t*(2*m:Nat)+s⁻¹*((3*m:Nat)+(3*N)*(D₀:Rat))≤(a/80)*N*N := by
    have byScale := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans xcap sparse) np
    apply Rat.le_trans _ byScale
    unfold x
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at hT ⊢
    grind only
  change sourceFee+N/(W:Rat)+(slotRate+12*B.pathRoleError)*N + _ ≤ a*N/16
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  change _ + ((g:Rat)*d+t*(2*m:Nat)+B.pathRoleError*((g:Rat)*(3*N))+
     s⁻¹*((3*m:Nat)+(3*N)*(D₀:Rat))) ≤ a*N/16*N
  have erole : (2*N)*(B.pathRoleError*(3*N))=6*B.pathRoleError*N*N := by grind only
  rw [erole] at hr
  have combine := rat_add_le
    (rat_add_le (rat_add_le source' widen') drift') (rat_add_le error' om)
  simp only [Rat.div_def] at combine hr ⊢
  grind only

end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble

/-- Five independent named source components occupy the single source
allowance; each must use the same original host column. -/
theorem path_source_components_small {v : Nat} {a debt paint pins old fresh : Rat} (v0 : 0<v)
    (D : debt≤(a/400)*((v:Rat)*(v:Rat))) (P : paint≤(a/400)*((v:Rat)*(v:Rat)))
    (H : pins≤(a/400)*((v:Rat)*(v:Rat))) (O : old≤(a/400)*((v:Rat)*(v:Rat)))
    (F : fresh≤(a/400)*((v:Rat)*(v:Rat))) :
    (debt+paint+pins+old+fresh)/(v:Rat)≤(a/80)*(v:Rat) := by
  have p := Rat.natCast_pos.mpr v0
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  simp only [Rat.div_def] at D P H O F ⊢
  grind only

end BHPT.AtomPrep.PinMerge
