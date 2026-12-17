module
public import BHPT.PathCaseASourceFinite
public import BHPT.PathCaseAOrigPinFloor
public import BHPT.PathCaseAOrigOldDirect
public import BHPT.TerminalPinMargin

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun

variable {v g K c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v)
    (fee : U.Modest R.primaryWeight (24*v))
    {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (M : BulkSelection A)

noncomputable def pathPinFee (H δ e : Rat) (horizon : Nat) (y : Fin v) : Rat :=
  (v:Rat)*(2*((v:Rat)/(horizon:Rat)))+X.hubFee R fee A Q low D₀ M H δ e y

/-- Wide winner columns and the literal masked pin bank.  The four
source terms are paid with one fixed precision; the geometric term has
one finite uniform host-order cutoff.  The winner bank is the actual
two-shore bank, never a uniform surrogate. -/
theorem path_pin_fee_finite (H δ e a : Rat) (H0 : 0≤H) (a0 : 0<a)
    (z1 : M.ζ≤1)
    (horizon : Nat) (hp : 0<horizon)
    (chord : 4000/a≤(horizon:Rat))
    (read : 3*δ+48*(P.bank.scale*A.upper)*e≤a/2000)
    (inflation : M.ζ*(48*H)≤a/2000)
    (round : ((X.hub.length:Rat)/(v:Rat))*(24*(Q:Rat))/((2^P.rounds:Nat):Rat)≤a/2000)
    (C j : Nat)
    (small : ∀ y,D₀*(1+(oldNeighbors M.old y).length+(PinColumnGuard.skeletonRows M.sk y).length+
      (D₀+1)^M.radius+M.Z.length*D₀)≤2^(C*(v.log2.log2+1)^j))
    (cut : pathDegreeSparseCutoff C j (48*H) (a/2000)≤v)
    (y : Fin v) :
    X.pathPinFee fee A Q low D₀ M H δ e horizon y≤(a/400)*((v:Rat)*(v:Rat)) := by
  let N : Rat := v
  have Nv : 0<N := Rat.natCast_pos.mpr A.order
  have N0 := Rat.le_of_lt Nv
  have f2 := Rat.mul_nonneg N0 N0
  let L := D₀*(1+(oldNeighbors M.old y).length+(PinColumnGuard.skeletonRows M.sk y).length+
      (D₀+1)^M.radius+M.Z.length*D₀)
  have a' := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2000))
  have G0 := Rat.mul_nonneg (by decide : (0:Rat)≤48) H0
  have rare := path_degree_sparse_fee C j G0 a' cut (small y)
  change (L:Rat)*(48*H)≤(a/2000)*N at rare
  have hguard : (1+M.ζ)*(24*N*(H*(L:Rat)))≤(a/2000)*(N*N) := by
    have x := Rat.mul_le_mul_of_nonneg_right z1
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤24) N0)
        (Rat.mul_nonneg H0 (Rat.natCast_nonneg (a:=L))))
    have w := Rat.mul_le_mul_of_nonneg_right rare N0
    grind only
  have halloc : 2/(horizon:Rat)≤a/2000 := by
    have h := Rat.natCast_pos.mpr hp
    apply Rat.le_of_mul_le_mul_right _ h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
    have k := Rat.mul_le_mul_of_nonneg_right chord (Rat.le_of_lt a0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt a0)] at k
    have d := Rat.mul_le_mul_of_nonneg_right k
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2000)))
    simp only [Rat.div_def]
    grind only
  change ((X.hub.length:Rat)/N)*(24*(Q:Rat))/((2^P.rounds:Nat):Rat)≤a/2000 at round
  have read' := Rat.mul_le_mul_of_nonneg_left read f2
  have alloc' := Rat.mul_le_mul_of_nonneg_left halloc f2
  have inf' := Rat.mul_le_mul_of_nonneg_right inflation f2
  have round' := Rat.mul_le_mul_of_nonneg_right round f2
  have cancel := Rat.mul_inv_cancel N (Rat.ne_of_gt Nv)
  have eqRound : ((X.hub.length:Rat)/N)*(24*(Q:Rat))/((2^P.rounds:Nat):Rat)*(N*N)=
      N*(X.hub.length:Rat)*(24*(Q:Rat)/((2^P.rounds:Nat):Rat)) := by
    simp only [Rat.div_def]
    calc
      _ = ((X.hub.length:Rat)*(24*(Q:Rat))*(((2^P.rounds:Nat):Rat))⁻¹*N)*(N*N⁻¹) := by grind only
      _ = _ := by rw [cancel,Rat.mul_one];grind only
  rw [eqRound] at round'
  unfold pathPinFee hubFee BulkHubPrice.collateral BulkHubPrice.dyadic BulkHubOffer.incomingGuardFee
  change N*(2*(N/(horizon:Rat)))+
      ((1+M.ζ)*(24*N*(H*(L:Rat)))+
        (N^2*(3*δ+48*(P.bank.scale*A.upper)*e)+N*(X.hub.length:Rat)*(24*(Q:Rat)/((2^P.rounds:Nat):Rat)))+
        M.ζ*(H*(48*N*N)))≤(a/400)*(N*N)
  rw [Rat.pow_succ,Rat.pow_one]
  simp only [Rat.div_def] at round' alloc' read' inf' hguard ⊢
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition

/-- The inherited signed old-direct estimate pays both skeleton strata
and the true link drift. The product is counted before the cutoff. -/
theorem path_predecessor_fee_finite (v width misses C j : Nat)
    (A δ e link tail a : Rat) (v0 : 0<v) (A0 : 0≤A) (a0 : 0<a)
    (calibration : 6*δ+288*A^4*e+48*(A*A*link)+tail≤a/800)
    (small : width*misses≤2^(C*(v.log2.log2+1)^j))
    (cut : pathDegreeSparseCutoff C j (24*A^3) (a/800)≤v) :
    (v:Rat)^2*Scaffold.predecessorToll v width misses A δ e link tail≤(a/400)*((v:Rat)*(v:Rat)) := by
  let N : Rat := v
  have p : 0<N := Rat.natCast_pos.mpr v0
  have n0 := Rat.le_of_lt p
  have a' := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<800))
  have amp := Rat.mul_nonneg (by decide : (0:Rat)≤24) (Rat.pow_nonneg (n:=3) A0)
  have h := path_degree_sparse_fee C j amp a' cut small
  have q := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have z := Rat.mul_inv_cancel N (Rat.ne_of_gt p)
  change ((width*misses:Nat):Rat)*(24*A^3)*N⁻¹≤(a/800)*N*N⁻¹ at q
  rw [Rat.mul_assoc (a/800),z,Rat.mul_one] at q
  have eq : Scaffold.spineUnit v A*((width*misses:Nat):Rat)=
      ((width*misses:Nat):Rat)*(24*A^3)*N⁻¹ := by
    unfold Scaffold.spineUnit
    simp only [Rat.natCast_mul (a:=24),Rat.natCast_ofNat,Rat.natCast_mul (a:=v),Rat.div_def,Rat.inv_mul_rev]
    change (24*N)*(A^3*(N⁻¹*N⁻¹))*((width*misses:Nat):Rat)=_
    calc
      _ = (((width*misses:Nat):Rat)*(24*A^3)*N⁻¹)*(N*N⁻¹) := by grind only
      _ = _ := by rw [z,Rat.mul_one]
  have bill : Scaffold.predecessorToll v width misses A δ e link tail≤a/400 := by
    unfold Scaffold.predecessorToll Scaffold.spineToll
    rw [eq]
    simp only [Rat.div_def] at q calibration ⊢
    grind only
  have final := Rat.mul_le_mul_of_nonneg_left bill (Rat.mul_nonneg n0 n0)
  change N^2*Scaffold.predecessorToll v width misses A δ e link tail≤(a/400)*(N*N)
  rw [Rat.pow_succ,Rat.pow_one,Rat.mul_comm (a/400)]
  exact final

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
