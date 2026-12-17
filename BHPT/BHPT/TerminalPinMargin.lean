module
public import BHPT.TerminalPinMenuEnroll
public import BHPT.AtomBulkFinishExposure

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble PinColor
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}

private theorem host_mass_total_le (room : ∀ y,hostPinLoad H y≤v) :
    ((H.map HubPlacement.pins).sum:Rat)≤(v:Rat)*(v:Rat) := by
  rw [←host_load_total]
  have a := rat_sum_map_le (List.finRange v) (fun y=>(hostPinLoad H y:Rat))
    (fun _=>(v:Rat)) (fun y _=>Rat.natCast_le_natCast.mpr (room y))
  rw [rat_sum_const,List.length_finRange] at a
  rwa [cast_sum_nat,List.map_map,Function.comp_def]

namespace BulkHubOffer
variable (A : BulkHubOffer P H)

theorem incoming_cost_from_mass (D : Nat) (degree : ∀ a,(rosterIncidence H a).length≤D)
    (tag : Fin c) (y : Fin v) (room : ∀ x,hostPinLoad H x≤v) :
    let cost := (A.incomingColumn D degree tag y).cost P
    0≤cost ∧ cost≤P.bank.scale*A.upper := by
  intro cost
  have v0 := Rat.natCast_pos.mpr A.order
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr v0)
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)
  let unit (h : HubPlacement v g) := BulkWire.allow P (BulkWinner.wire h y tag)
  have eq : cost=(v:Rat)⁻¹*(H.map unit).sum := by
    change (A.incomingColumn D degree tag y).cost P=_
    unfold incomingColumn BulkColumn.cost
    rw [←rat_sum_map_scale]
    conv => rhs; rw [←bulk_map_fin]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    let h := H.get i
    have p := Rat.natCast_pos.mpr (A.active h (List.get_mem H i))
    change ((v:Rat)⁻¹*((h.pins:Rat)*((h.pins:Rat)⁻¹))).abs*
      (([BulkWinner.wire h y tag]:List (BulkWire v g c)).length:Rat)*
      (([BulkWinner.wire h y tag].map (BulkWire.allow P)).prod)=_
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.mul_one,Rat.abs_of_nonneg inv0]
    simp [unit,h]
  rw [eq]
  have nonneg : ∀ h∈H,0≤unit h := fun h _=>BulkWire.allow_nonneg P _
  refine ⟨Rat.mul_nonneg inv0 (sum_nonneg H unit nonneg),?_⟩
  have point (h : HubPlacement v g) (hm : h∈H) :
      unit h≤A.price*(h.pins:Rat) := by
    have p := Rat.natCast_pos.mpr (A.active h hm)
    have pinv := Rat.inv_mul_cancel _ (Rat.ne_of_gt p)
    have z := Rat.mul_le_mul_of_nonneg_right (A.one h hm y tag) (Rat.le_of_lt p)
    change (h.pins:Rat)⁻¹*unit h*(h.pins:Rat)≤_ at z
    grind
  have q := rat_sum_map_le H unit (fun h=>A.price*(h.pins:Rat)) point
  rw [rat_sum_map_scale] at q
  have total := host_mass_total_le (H:=H) room
  have u := Rat.le_trans q (Rat.mul_le_mul_of_nonneg_left
    (by simpa only [cast_sum_nat,List.map_map,Function.comp_def] using total) A.price0)
  have t := Rat.mul_le_mul_of_nonneg_left u inv0
  have eq : (v:Rat)⁻¹*(A.price*((v:Rat)*(v:Rat)))=P.bank.scale*A.upper := by
    unfold price
    rw [Rat.div_def]
    grind
  rwa [eq] at t

theorem incoming_ideal_from_mass (M : Rat) (M0 : 0≤M)
    (face : ∀ h∈H,∀ y,A.profile h.site y≤M) (room : ∀ x,hostPinLoad H x≤v)
    (y : Fin v) : A.incomingIdeal y≤M*(v:Rat) := by
  have v0 := Rat.natCast_pos.mpr A.order
  have im := Rat.inv_mul_cancel _ (Rat.ne_of_gt v0)
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr v0)
  let u := M*(v:Rat)⁻¹
  have u0 := Rat.mul_nonneg M0 inv0
  have b (h : HubPlacement v g) (hm : h∈H) :
      rosterBase A.profile h y≤u*(h.pins:Rat) := by
    have t := Rat.mul_le_mul_of_nonneg_right (face h hm y)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=h.pins)) inv0)
    change A.profile h.site y*((h.pins:Rat)*(v:Rat)⁻¹)≤_ at t
    unfold rosterBase u
    grind
  have t := rat_sum_map_le H _ _ b
  rw [rat_sum_map_scale] at t
  have total := host_mass_total_le (H:=H) room
  have f := Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left
    (by simpa only [cast_sum_nat,List.map_map,Function.comp_def] using total) u0)
  change A.incomingIdeal y≤u*((v:Rat)*(v:Rat)) at f
  have e : u*((v:Rat)*(v:Rat))=M*(v:Rat) := by dsimp only [u]; grind
  rwa [e] at f


end BulkHubOffer

/-- The column prices the transpose of the literal guard. All four
primitive size bounds can come from separate source ledgers; no product
of those ledgers and no full-bank bound is needed. -/
theorem guard_column_exponent (z D r old sk rare : Nat) (z0 : 0<z)
    (d : D+1≤2^z) (rle : r≤z) (ole : old≤2^z) (sle : sk≤2^z) (rarele : rare*D≤2^z) :
    D*(1+old+sk+(D+1)^r+rare*D)≤2^(5*z^2) := by
  let b := (2:Nat)^z
  have b0 : 0<b := Nat.pow_pos (by decide)
  have b2 : 2≤b := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤z by omega)
  have note : b≤b^z := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right b0 (show 1≤z by omega)
  have ball : (D+1)^r≤b^z := Nat.le_trans (Nat.pow_le_pow_left d r) (Nat.pow_le_pow_right b0 rle)
  have bound : 1+old+sk+(D+1)^r+rare*D≤5*b^z := by
    have a := Nat.le_trans ole note
    have c := Nat.le_trans sle note
    have f := Nat.le_trans rarele note
    have g := Nat.le_trans (show 1≤b by omega) note
    omega
  have e : D≤b := Nat.le_trans (Nat.le_succ _) d
  have u := Nat.mul_le_mul e bound
  have b3 : 5≤b^3 := Nat.le_trans (by decide : (5:Nat)≤2^3) (Nat.pow_le_pow_left b2 3)
  have w := Nat.mul_le_mul_right (b^z) (Nat.mul_le_mul_left b b3)
  have t : b*(5*b^z)≤b^(z+4) := by
    calc
      _ = (b*5)*b^z := (Nat.mul_assoc ..).symm
      _ ≤ (b*b^3)*b^z := w
      _ = b^(z+4) := by rw [←Nat.pow_succ',←Nat.pow_add,Nat.add_comm]
  have exp : z*(z+4)≤5*z^2 := by
    have a : z+4≤5*z := by omega
    have l := Nat.mul_le_mul_left z a
    simpa only [Nat.pow_two,Nat.mul_left_comm] using l
  apply Nat.le_trans (Nat.le_trans u t)
  dsimp [b]
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) exp

theorem guard_fee_at_cutoff (C j : Nat) (C0 : 0<C) (M ζ : Rat) (M0 : 0≤M) (ζ0 : 0<ζ)
    (D r : Nat) (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v))
    (large : bulkGuardCutoff (5*C^2) (2*j) M ζ≤v)
    (poly : let z := C*(v.log2.log2+1)^j
      D+1≤2^z ∧ r≤z ∧ Z.length*D≤2^z ∧
      (∀ y,(oldNeighbors old y).length≤2^z) ∧
      ∀ y,(PinColumnGuard.skeletonRows sk y).length≤2^z) (y : Fin v) :
    (1+ζ)*BulkHubOffer.incomingGuardFee old sk Z r D M y≤ζ/4*(v:Rat) := by
  let z := C*(v.log2.log2+1)^j
  obtain ⟨d,b,f,oldB,skB⟩ := poly
  have z0 : 0<z := Nat.mul_pos C0 (Nat.pow_pos (by omega))
  have B := guard_column_exponent z D r _ _ _ z0 d b (oldB y) (skB y) f
  have E : 5*z^2=(5*C^2)*(v.log2.log2+1)^(2*j) := by
    unfold z
    rw [Nat.mul_pow,←Nat.pow_mul, Nat.mul_comm j 2,Nat.mul_assoc]
  rw [E] at B
  have q := bulk_guard_from_cutoff (5*C^2) (2*j) M ζ M0 ζ0 v large _ B
  unfold BulkHubOffer.incomingGuardFee
  grind


open TerminalMoments (natCeil natCeil_between)

private theorem real_le_nat_ceil (x : Rat) : x≤(natCeil x:Rat) := by
  refine Rat.le_trans (Rat.le_ceil (x:=x)) ?_
  rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]
  unfold natCeil
  omega

private theorem nat_ceil_pos_arg {x : Rat} (h : 0<natCeil x) : 0<x := by
  by_cases p : 0<x
  · exact p
  · have e := Rat.ceil_le_iff.mpr (show x≤(0:Int) by
      change x≤0; exact Rat.not_lt.mp p)
    unfold natCeil at h
    omega

namespace BulkHubOffer
variable (A : BulkHubOffer P H)

def incomingTarget (ε : Rat) (y : Fin v) : Nat :=
  natCeil (A.incomingIdeal y-3*ε*(v:Rat))

theorem incoming_target_price (ε : Rat) (y : Fin v) :
    A.incomingIdeal y-3*ε*(v:Rat)≤(A.incomingTarget ε y:Rat) :=
  real_le_nat_ceil _

include A in
theorem incoming_rounding_from_fibres (L : Nat) (room : ∀ y,hostPinLoad H y≤v)
    (low : ∀ h∈H,v≤L*h.pins) (ζ : Rat)
    (bits : (L:Rat)≤ζ/4*((2^P.rounds:Nat):Rat)) :
    (H.length:Rat)/((2^P.rounds:Nat):Rat)≤ζ/4*(v:Rat) := by
  have v0 := Rat.natCast_pos.mpr A.order
  have q0 := Rat.natCast_pos.mpr (Nat.pow_pos (n:=P.rounds) (show 0<2 by decide))
  have sum := rat_sum_map_le H (fun _=>(v:Rat)) (fun h=>(L:Rat)*(h.pins:Rat))
    (fun h m=> by exact_mod_cast low h m)
  rw [rat_sum_const,rat_sum_map_scale] at sum
  have cast : ((H.map HubPlacement.pins).sum:Rat)=(H.map (fun h => (h.pins:Rat))).sum := by
    simp only [cast_sum_nat,List.map_map,Function.comp_def]
  rw [←cast] at sum
  have total := host_mass_total_le (H:=H) room
  have b := Rat.le_trans sum (Rat.mul_le_mul_of_nonneg_left total Rat.natCast_nonneg)
  have n : (H.length:Rat)≤(L:Rat)*(v:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ v0
    exact Rat.le_trans b (by grind)
  have r := Rat.le_trans n (Rat.mul_le_mul_of_nonneg_right bits (Rat.le_of_lt v0))
  apply Rat.le_of_mul_le_mul_right _ q0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
  exact Rat.le_trans r (by grind)

/-- Uniform calibration at a true incoming column. The observed score
precision is paid against total hub mass; the rounding licence is
exactly the bank's existing minimum-fibre licence. -/
theorem incoming_uniform_margin (D L C j : Nat) (C0 : 0<C)
    (degree : ∀ a,(rosterIncidence H a).length≤D) (tag : Fin c)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (M ζ δ e ε : Rat) (M0 : 0≤M) (ζ0 : 0<ζ) (δ0 : 0≤δ) (e0 : 0≤e) (ε0 : 0<ε)
    (room : ∀ x,hostPinLoad H x≤v)
    (low : ∀ h∈H,v≤L*h.pins)
    (bits : (L:Rat)≤ζ/4*((2^P.rounds:Nat):Rat))
    (large : bulkGuardCutoff (5*C^2) (2*j) M ζ≤v)
    (poly : let z := C*(v.log2.log2+1)^j
      D+1≤2^z ∧ r≤z ∧ Z.length*D≤2^z ∧
      (∀ y,(oldNeighbors old y).length≤2^z) ∧
      ∀ y,(PinColumnGuard.skeletonRows sk y).length≤2^z)
    (feeBudget : 3*δ+P.bank.scale*A.upper*e+ζ*(M+1/2)≤ε)
    (integer : ε⁻¹≤(v:Rat)) (y : Fin v) :
    let b := (1+ζ)*incomingGuardFee old sk Z r D M y+
        ((3*δ+(A.incomingColumn D degree tag y).cost P*e)*(v:Rat)+
        (H.length:Rat)/((2^P.rounds:Nat):Rat))+ζ*(M*(v:Rat))
    0≤b ∧ (0<A.incomingTarget ε y→
      (A.incomingTarget ε y:Rat)+ε*(v:Rat)+b≤A.incomingIdeal y) := by
  intro b
  have g := guard_fee_at_cutoff C j C0 M ζ M0 ζ0 D r old sk Z large poly y
  have m := A.incoming_cost_from_mass D degree tag y room
  have q := A.incoming_rounding_from_fibres L room low ζ bits
  have p := Rat.mul_le_mul_of_nonneg_right
    (rat_add_le (Rat.le_refl (a:=3*δ)) (Rat.mul_le_mul_of_nonneg_right m.2 e0))
    (Rat.natCast_nonneg (a:=v))
  have u := Rat.mul_le_mul_of_nonneg_right feeBudget (Rat.natCast_nonneg (a:=v))
  have G : 0≤incomingGuardFee old sk Z r D M y := Rat.mul_nonneg M0 Rat.natCast_nonneg
  have Q : 0≤(H.length:Rat)/((2^P.rounds:Nat):Rat) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr
      (Rat.natCast_pos.mpr (Nat.pow_pos (n:=P.rounds) (show 0<2 by decide)))))
  have zeros : 0≤b := by
    dsimp only [b]
    have zg := Rat.mul_nonneg (show 0≤1+ζ by grind) G
    have ze := Rat.mul_nonneg m.1 e0
    have zi := Rat.mul_nonneg (Rat.le_of_lt ζ0) (Rat.mul_nonneg M0 (Rat.natCast_nonneg (a:=v)))
    have zn := Rat.natCast_nonneg (a:=v)
    exact Rat.add_nonneg (Rat.add_nonneg zg (Rat.add_nonneg
      (Rat.mul_nonneg (by grind) zn) Q)) zi
  refine ⟨zeros,?_⟩
  intro pos
  have paid : b≤ε*(v:Rat) := by
    dsimp only [b]
    simp only [Rat.div_def] at g q u
    grind
  have int := Rat.mul_le_mul_of_nonneg_left integer (Rat.le_of_lt ε0)
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ε0)] at int
  have xp : 0<A.incomingIdeal y-3*ε*(v:Rat) := nat_ceil_pos_arg pos
  have up := (natCeil_between _ (Rat.le_of_lt xp)).2
  change (A.incomingTarget ε y:Rat)<A.incomingIdeal y-3*ε*(v:Rat)+1 at up
  grind

end BulkHubOffer

namespace BulkHubOffer
variable (A : BulkHubOffer P H)

/-- The previous ζ/8 calibrations on merge and concentration error
are sufficient once the explicit fixed reserve-price factor is paid. -/
theorem incoming_fee_from_calibration (p ζ M δ e ε : Rat) (p0 : 0<p) (M0 : 0≤M)
    (ζ0 : 0≤ζ) (ζ1 : ζ≤1) (d : δ≤ζ/8) (e0 : 0≤e) (es : e≤ζ/8)
    (scale : P.bank.scale=inflation p ζ) (upper : A.upper≤M)
    (fee : ζ*(M+1+M/(4*(p*p)))≤ε) :
    3*δ+P.bank.scale*A.upper*e+ζ*(M+1/2)≤ε := by
  have p2 := Rat.mul_pos p0 p0
  have pinv := Rat.le_of_lt (Rat.inv_pos.mpr p2)
  have bank : P.bank.scale≤2*(p*p)⁻¹ := by
    rw [scale,inflation,Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (by grind) pinv
  have up := Rat.mul_le_mul_of_nonneg_right upper P.bank.scale_nonneg
  have t := Rat.mul_le_mul_of_nonneg_right
    (Rat.le_trans (by grind : P.bank.scale*A.upper≤P.bank.scale*M)
      (Rat.mul_le_mul_of_nonneg_right bank M0)) e0
  have q := Rat.mul_le_mul_of_nonneg_left es (Rat.mul_nonneg (Rat.mul_nonneg
    (by decide : (0:Rat)≤2) pinv) M0)
  have z : 2*(p*p)⁻¹*M*(ζ/8)=ζ*(M/(4*(p*p))) := by
    rw [Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [z] at q
  have s := Rat.le_trans t q
  clear t q
  simp only [Rat.div_def] at d fee s ⊢
  grind

end BulkHubOffer

/-- Complete local incoming threshold: guard loss, integer rounding,
and the joint late pin-injection lower tail at one host order. -/
def incomingProofCutoff (C j D J : Nat) (M ζ ε : Rat) : Nat :=
  max (bulkGuardCutoff (5*C^2) (2*j) M ζ)
    (max (PinSample.pinRetentionCutoff (2*(D+1)) J ε) (natCeil ε⁻¹))

theorem incoming_proof_cutoff_spec (C j D J v : Nat) (M ζ ε : Rat)
    (h : incomingProofCutoff C j D J M ζ ε≤v) :
    bulkGuardCutoff (5*C^2) (2*j) M ζ≤v ∧
    PinSample.pinRetentionCutoff (2*(D+1)) J ε≤v ∧ ε⁻¹≤(v:Rat) := by
  unfold incomingProofCutoff at h
  have u := Nat.le_trans (Nat.le_max_right ..) h
  exact ⟨Nat.le_trans (Nat.le_max_left ..) h,Nat.le_trans (Nat.le_max_left ..) u,
    Rat.le_trans (real_le_nat_ceil _) (Rat.natCast_le_natCast.mpr
      (Nat.le_trans (Nat.le_max_right ..) u))⟩

end BHPT.AtomPrep.PinMerge
