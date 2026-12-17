module
public import BHPT.PathCaseAMarkClosure
public import BHPT.PathCaseADegreeFinite

@[expose] public section

/-! One actual P1 budget: full normalized signed row, one geometric
edge-volume loss, clipped source guests, existing secondary count,
and the same signed marked correction. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge AtomDecomposition PathCase.PTilt
variable {g K w l c n A D₀ : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder n))
    {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K (hostOrder n))
    (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder n) c)
    {H : List (HubPlacement (hostOrder n) g)} {b M : Rat}
local notation "D" => AtomDecomposition.Trim.body (S.trim C high ok)
local notation "v" => hostOrder n
local notation "v0" => (Nat.succ_pos (2*n))
local notation "V" => (rosterLoadProfile H n v0)

theorem full_path_unpainted_debit
    (clean : R.clean (S.flagged C high ok))
    (L : RosterJointBook H n A b M V) (U : Volume C n)
    (n0 : 0<n) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (t0 : 0<b/2) (t1 : b/2≤1) (u1 : 1≤M+b/2)
    (src : Fin (D).jobs.length→Option (Fin v))
    (owned : ∀ j,src j=none ∨ ∃ h∈H,src j=some h.site ∧ h.guest=(B.job j).guest)
    (regular : L.RegularSources) (stock : 0<(V).stock)
    (unexceptional : ∀ i,0<(C i).count→i∉L.badGuests)
    (degree : ∀ x,(rosterIncidence H (.inl x)).length≤D₀)
    (limit : Fin g→Nat) (cost : (D).Costed w v limit)
    (within : ∀ i,(W.family i).order≤v)
    (Mvol : Rat) (count : (U.ordinary:Rat)+(tipsDue C:Rat)≤B.ordinaryEdges+Mvol)
    (y : Fin v)
    (mass : Volume.fraction (n:=n) U.unpinned=(V).stock)
    (Q : PathJointBook L (U.input (L.cutLaw v0 b0 b1 m1 none)
      (S.preTiltParents C high ok B L v0 b0 b1 m1 src)))
    (laws : ∀ j,(B.cell j).source=Q.cutLaw v0 t0 t1 u1 (src j)) :
    let J := S.preTiltParents C high ok B L v0 b0 b1 m1 src
    let I := U.input (L.cutLaw v0 b0 b1 m1 none) J
    let φ := BulkBoard.pathFlux (L.law none) I y
    let prim := B.sourcePlan (fun _=>1) y
    offDegree (p1Joint (L.law none) I) y -
      (1+6*(M+b/2)*((A*D₀:Nat):Rat)+
        (Mvol+BulkBoard.linkCharge D)*(2*anchorSum φ)/((v:Rat)*(v:Rat))) ≤
      (B.pathOrdinaryNominal (S.pathChanges C high ok clean B) y+prim)/(v:Rat) := by
  intro J I φ prim
  have links (i : Fin g) : (((D) i).anchors.map ((D) i).linkDegree).sum=2*((D) i).linkCount :=
    (S.sound i).link_sum
  have E := B.uncolored_path_roster_loss cost links within y L I Q degree regular stock t0 t1 u1 src owned laws
  have good := S.marked_sources_open C high ok B L regular src owned unexceptional
  have tips := S.marks_signed_tilt_correction C high ok B clean L I Q stock b0 b1 m1 t0 t1 u1 src laws good y
  have hs := B.path_degree_correction_exact (S.pathChanges C high ok clean B)
    (S.canonical_spur_degree_one C high ok clean B) y
  rw [tips] at hs
  have m := (U.mass_eq (L.cutLaw v0 b0 b1 m1 none) J).trans mass
  have h := p1_scaled_row_lower v0 L I Q.stock m (Rat.le_of_lt b0) y
  have f := U.normalized_p1_flux (L.cutLaw v0 b0 b1 m1 none) J (L.law none) n0 y
  change (((v-1:Nat):Rat)/(v:Rat))*anchorSum (p1Joint (L.law none) I y) = (U.ordinary:Rat)*(2*anchorSum φ)/((v:Rat)*(v:Rat))+
    ((tipList C).map fun t=>1+J.shifted I.shift t y).sum/(v:Rat) at f
  have h' : offDegree (p1Joint (L.law none) I) y-1≤(U.ordinary:Rat)*(2*anchorSum φ)/((v:Rat)*(v:Rat))+
    ((tipList C).map fun t=>1+J.shifted I.shift t y).sum/(v:Rat) := f ▸ h
  let N : Rat := v
  let Z : Rat := 2*anchorSum φ
  let α : Rat := 6*(M+b/2)*((A*D₀:Nat):Rat)
  let T := ((tipList C).map fun t=>1+J.shifted I.shift t y).sum
  let O := B.pathOrdinaryNominal (S.pathChanges C high ok clean B) y
  let l := BulkBoard.linkCharge D
  let M₀ := B.ordinaryEdges
  let a : Rat := U.ordinary
  let t : Rat := tipsDue C
  change offDegree (p1Joint (L.law none) I) y-1≤a*Z/(N*N)+T/N at h'
  change O=B.uncoloredDegree y+(T-t*Z/N) at hs
  have vp : 0<N := Rat.natCast_pos.mpr v0
  have nv := Rat.mul_inv_cancel N (Rat.ne_of_gt vp)
  have Z0 : 0≤Z := Rat.mul_nonneg (by decide) (sum_nonneg _ _
    (fun z _=>BulkBoard.path_flux_nonneg L I Q y z (Rat.le_of_lt t0)))
  have hn : 0≤(N*N)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos vp vp))
  have H := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (show a+t≤M₀+Mvol from count) Z0) hn
  have ea : (M₀-l)*Z-α*N*N≤N*(B.uncoloredDegree y+prim) := by
    change (M₀-l)*Z-6*(M+b/2)*N*N*((A*D₀:Nat):Rat)≤N*(B.uncoloredDegree y+prim) at E
    unfold α
    grind
  have ee := Rat.mul_le_mul_of_nonneg_right ea hn
  change offDegree (p1Joint (L.law none) I) y-(1+α+(Mvol+l)*Z/(N*N))≤(O+prim)/N
  simp only [Rat.div_def,Rat.inv_mul_rev,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul] at h' hs H ee ⊢
  have c : N*(N⁻¹*N⁻¹)=N⁻¹ := by rw [←Rat.mul_assoc,nv,Rat.one_mul]
  have c' : (α*N*N)*(N⁻¹*N⁻¹)=α := by
    calc
      _ = α*((N*N⁻¹)*(N*N⁻¹)) := by grind
      _ = _ := by rw [nv,Rat.mul_one,Rat.mul_one]
  rw [c',show N*(B.uncoloredDegree y+prim)*(N⁻¹*N⁻¹)=
      B.uncoloredDegree y*N⁻¹+prim*N⁻¹ from by
    calc
      _ = (B.uncoloredDegree y+prim)*(N*(N⁻¹*N⁻¹)) := by grind
      _ = _ := by rw [c,Rat.add_mul]] at ee
  have hx := congrArg (fun x : Rat=>x*N⁻¹) hs
  simp only [Rat.add_mul,Rat.neg_mul,Rat.mul_assoc] at hx
  simp only [Rat.mul_assoc] at H h' ee ⊢
  grind

end BHPT.AtomPrep.Parity.Program
