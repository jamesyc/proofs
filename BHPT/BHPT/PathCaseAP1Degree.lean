module
public import BHPT.AtomPathJointBook
public import BHPT.TerminalPinDegree
public import BHPT.AtomDecompItilt
public import BHPT.AtomDecompYlens

@[expose] public section

/-! Off-diagonal continuous degree conservation for the P1 law.
The original reserve density p-2a is not silently replaced by p,
and deleting the diagonal costs one, not an unexplained O(N) term. -/
namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble PathCase.PTilt TerminalMoments AtomDecomposition
variable {v g n A : Nat} {H : List (HubPlacement v g)} {δ M : Rat}

def offDegree (r : Fin v→Fin v→Rat) (y : Fin v) :=
  anchorSum (fun z => if y=z then 0 else r y z)

theorem offDegree_exact (r : Fin v→Fin v→Rat) (y : Fin v) :
    offDegree r y=anchorSum (r y)-r y y := by
  unfold offDegree anchorSum
  have e : (fun z => if y=z then (0:Rat) else r y z) =
      (fun z => r y z-(if z=y then r y y else 0)) := by
    funext z
    by_cases h : y=z
    · subst z
      simp [Rat.sub_self]
    · simp [h,Ne.symm h,Rat.sub_eq_add_neg,Rat.add_zero]
  rw [e,rat_sum_map_sub,Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange y) (fun _ => r y y)]

def p1Joint (J : SignedJointLaw v) (P : Input v) (y z : Fin v) :=
  P.normal*(((J.pathAlter P).joint (y,z)+(J.pathAlter P).joint (z,y))/2)+
    P.endMass+P.endpointBias y+P.endpointBias z+P.LMass*(P.shift y+P.shift z)

theorem p1_off_degree (v0 : 0<v)
    (B : RosterJointBook H n A δ M (rosterLoadProfile H n v0)) (P : Input v)
    (spine : P.spine=B.pathSpine)
    (mass : P.normal+P.pathMass+P.endMass=(rosterLoadProfile H n v0).stock)
    (y : Fin v) :
    offDegree (p1Joint (B.law none) P) y=offDegree B.residual y -
      ((v-1:Nat):Rat)*P.pathMass := by
  have eq (x y : Fin v) : p1Joint (B.law none) P x y=B.residual x y-P.pathMass :=
    (B.law none).path_physical_exact P (rosterLoadProfile H n v0).stock B.residual
      (fun x y => congrFun (congrFun spine.symm x) y) mass
      (fun x y => by rw [B.path_spine_residual,spine]) x y
  rw [offDegree_exact,offDegree_exact]
  rw [show p1Joint (B.law none) P y=(fun z => B.residual y z-P.pathMass) from funext (eq y)]
  unfold anchorSum
  rw [rat_sum_map_sub,rat_sum_const,List.length_finRange]
  have e : ((v-1:Nat):Rat)=(v:Rat)-1 := by
    have eq : v-1+1=v := Nat.sub_add_cancel (by omega)
    have h := congrArg (fun a : Nat => (a:Rat)) eq
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at h
    grind
  rw [e]
  simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.one_mul]
  grind

theorem p1_ideal_degree (v0 : 0<v)
    (B : RosterJointBook H n A δ M (rosterLoadProfile H n v0)) (P : Input v)
    (spine : P.spine=B.pathSpine)
    (mass : P.normal+P.pathMass+P.endMass=(rosterLoadProfile H n v0).stock)
    (order : v=2*n+1) (n0 : 0<n) (δ0 : 0≤δ) (a : Rat) (a0 : 0≤a)
    (y : Fin v) :
    Box (idealPinDegree H B.pin.O y+offDegree (p1Joint (B.law none) P) y+
      ((v-1:Nat):Rat)*(P.pathMass-2*a)-((v-1:Nat):Rat))
      (2*a*((v-1:Nat):Rat)+1) := by
  let V := ((v-1:Nat):Rat)
  let S := anchorSum (B.residual y)
  let inv := (v:Rat)⁻¹
  have stock := pin_and_residual_stock H order v0 n0 B y
  change idealPinDegree H B.pin.O y+(V*inv)*S=V at stock
  have step := p1_off_degree v0 B P spine mass y
  change offDegree (p1Joint (B.law none) P) y=offDegree B.residual y-V*P.pathMass at step
  have exactOff := offDegree_exact B.residual y
  change offDegree B.residual y=S-B.residual y y at exactOff
  have vinv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have iv0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have vEq : V=(v:Rat)-1 := by
    have j := congrArg (fun a : Nat => (a:Rat)) (Nat.sub_add_cancel (show 1≤v by omega))
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at j
    exact (show ((v-1:Nat):Rat)=(v:Rat)-1 by grind)
  have ideal : S-(V*inv)*S=inv*S := by
    rw [vEq]
    change S-(((v:Rat)-1)*(v:Rat)⁻¹)*S=(v:Rat)⁻¹*S
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.one_mul,vinv]
    grind
  have r0 : ∀ z,0≤B.residual y z := fun z => Rat.le_trans δ0 (B.reserve y z).1
  have r1 : ∀ z,B.residual y z≤1 := fun z => (B.reserve y z).2
  have S0 : 0≤S := sum_nonneg _ _ (fun z _ => r0 z)
  have S1 : S≤(v:Rat) := by
    dsimp [S,anchorSum]
    have j := rat_sum_map_le (List.finRange v) (B.residual y) (fun _ => 1) (fun z _ => r1 z)
    simpa only [rat_sum_const,List.length_finRange,Rat.mul_one] using j
  have m0 : 0≤inv*S := Rat.mul_nonneg iv0 S0
  have m1 : inv*S≤1 := by
    have j := Rat.mul_le_mul_of_nonneg_left S1 iv0
    change (v:Rat)⁻¹*S≤_ at j
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))] at j
    exact j
  rw [step,exactOff]
  change Box (idealPinDegree H B.pin.O y+(S-B.residual y y-V*P.pathMass)+
    V*(P.pathMass-2*a)-V) (2*a*V+1)
  have eq : idealPinDegree H B.pin.O y+(S-B.residual y y-V*P.pathMass)+
      V*(P.pathMass-2*a)-V=inv*S-B.residual y y-2*a*V := by
    simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg]
    grind
  rw [eq]
  have aV : 0≤2*a*V := Rat.mul_nonneg (Rat.mul_nonneg (by decide) a0) Rat.natCast_nonneg
  have f := r0 y
  have ff := r1 y
  constructor <;> grind

end BHPT.AtomPrep.PinMerge
