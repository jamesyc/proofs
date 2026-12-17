module
public import BHPT.PathCaseACensorRoster

@[expose] public section

/-! The reference row uses inclusive flux, scaled by (N-1)/N.
Removing the diagonal relative to that scaling costs at most one,
by the same residual law which determines the original P1 term. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PathCase.PTilt AtomDecomposition
variable {v g n A : Nat} {H : List (HubPlacement v g)} {b M : Rat}

theorem p1_scaled_row_lower (v0 : 0<v)
    (B : RosterJointBook H n A b M (rosterLoadProfile H n v0)) (I : Input v)
    (spine : I.spine=B.pathSpine)
    (mass : I.normal+I.pathMass+I.endMass=(rosterLoadProfile H n v0).stock)
    (b0 : 0≤b) (y : Fin v) :
    offDegree (p1Joint (B.law none) I) y-1≤
      (((v-1:Nat):Rat)/(v:Rat))*anchorSum (p1Joint (B.law none) I y) := by
  have eq (x z : Fin v) : p1Joint (B.law none) I x z=B.residual x z-I.pathMass :=
    (B.law none).path_physical_exact I (rosterLoadProfile H n v0).stock B.residual
      (fun x z => congrFun (congrFun spine.symm x) z) mass
      (fun x z => by rw [B.path_spine_residual,spine]) x z
  have c : ((v-1:Nat):Rat)=(v:Rat)-1 := by
    have h := congrArg (fun m : Nat => (m:Rat)) (Nat.sub_add_cancel (show 1≤v by omega))
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at h
    grind
  rw [offDegree_exact,eq,show p1Joint (B.law none) I y=(fun z=>B.residual y z-I.pathMass) from funext (eq y)]
  let s := anchorSum (B.residual y)
  have hs : s≤(v:Rat) := by
    simpa only [s,anchorSum,rat_sum_const,List.length_finRange,Rat.mul_one] using
      rat_sum_map_le (List.finRange v) (B.residual y) (fun _=>1) (fun z _ => (B.reserve y z).2)
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have hh := Rat.mul_le_mul_of_nonneg_right hs hi
  have hdiag : 0≤B.residual y y := Rat.le_trans b0 (B.reserve y y).1
  rw [show anchorSum (fun z=>B.residual y z-I.pathMass)=s-(v:Rat)*I.pathMass by
    unfold anchorSum
    rw [rat_sum_map_sub,rat_sum_const,List.length_finRange]
    rfl]
  have hcancel := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  rw [hcancel] at hh
  simp only [c,Rat.div_def,Rat.sub_eq_add_neg,Rat.add_mul,Rat.mul_add,Rat.mul_neg,Rat.neg_mul,
    Rat.one_mul,←Rat.mul_assoc,hcancel,Rat.one_mul]
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.one_mul]
  rw [Rat.mul_comm s] at hh
  grind

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.Parity.Volume
open Coins Nibble Binary Decomp AtomDecomposition PathCase PathCase.PTilt PinMerge
variable {g n : Nat} {F : Family g} {D : (i : Fin g)→BarePacking (F i)}
    {C : Plans D} (V : Volume C n) (J₀ : EdgeLaw (hostOrder n))
    (A : ParentLaws C (hostOrder n))

theorem normalized_p1_flux (J : SignedJointLaw (hostOrder n))
    (n0 : 0<n) (y : Fin (hostOrder n)) :
    let I := V.input J₀ A
    let q := BulkBoard.pathFlux J I y
    let v : Rat := hostOrder n
    (((hostOrder n-1:Nat):Rat)/v)*anchorSum (p1Joint J I y) =
      (V.ordinary:Rat)*(2*anchorSum q)/(v*v)+
      ((tipList C).map fun t=>1+A.shifted I.shift t y).sum/v := by
  intro I q v
  let t := (tipList C).map fun i=>1+A.shifted I.shift i y
  let U := anchorSum q
  let p : Rat := hostBudget n
  have v0 : 0<hostOrder n := Nat.succ_pos _
  have vp : 0<v := Rat.natCast_pos.mpr v0
  have np : 0<(n:Rat) := Rat.natCast_pos.mpr n0
  have hp : p=(n:Rat)*v := by simp only [p,v,hostBudget,Rat.natCast_mul]
  have m : ((hostOrder n-1:Nat):Rat)=2*(n:Rat) := by
    simp only [hostOrder,Nat.add_sub_cancel,Rat.natCast_mul,Rat.natCast_ofNat]
  have e (z : Fin (hostOrder n)) : p1Joint J I y z=
      I.normal*q z+((tipList C).map fun t=>A.uniformEdge I.shift t y z).sum/p := by
    have h := V.endpoint_total J₀ A y z
    change ((tipList C).map (fun t => A.uniformEdge I.shift t y z)).sum/p =
      I.endMass+I.endpointBias y+I.endpointBias z+I.LMass*(I.shift y+I.shift z) at h
    unfold p1Joint q BulkBoard.pathFlux
    rw [h]
    grind
  have ea (i : Tip C) : avg (A.uniformEdge I.shift i y)=(1+A.shifted I.shift i y)/2 := by
    unfold ParentLaws.uniformEdge
    rw [avg_div,avg_add,avg_const v0,Rat.add_comm]
    have mean : avg (A.shifted I.shift i)=1 := by
      unfold ParentLaws.shifted
      cases h : A.secondary i
      · simpa only [h,Bool.false_eq_true,ite_false,Rat.add_zero] using A.profile_avg i v0
      · simp only [ite_true,avg_add,avg_scale,A.profile_avg i v0,Input.shift_mean,Rat.mul_zero,Rat.add_zero]
    rw [mean]
  have em (i : Tip C) : anchorSum (A.uniformEdge I.shift i y)=v*((1+A.shifted I.shift i y)/2) := by
    have h := congrArg (fun r : Rat=>r*v) (ea i)
    change anchorSum (A.uniformEdge I.shift i y)/v*v=_ at h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt vp),Rat.mul_comm _ v] at h
    exact h
  have z : anchorSum (fun z=>((tipList C).map fun i=>A.uniformEdge I.shift i y z).sum/p) =
      (v/2)*t.sum/p := by
    unfold anchorSum
    simp only [Rat.div_def]
    rw [show (fun z => ((tipList C).map fun i=>A.uniformEdge I.shift i y z).sum*p⁻¹)=
      (fun z => p⁻¹*((tipList C).map fun i=>A.uniformEdge I.shift i y z).sum) from funext (fun _=>Rat.mul_comm ..)]
    rw [rat_sum_map_scale,rat_sum_map_swap]
    change p⁻¹*((tipList C).map fun i=>anchorSum (A.uniformEdge I.shift i y)).sum=_
    simp only [em,Rat.div_def,Rat.mul_assoc]
    rw [show (fun i=>v*((1+A.shifted I.shift i y)*2⁻¹))=
      (fun i=> (v*2⁻¹)*(1+A.shifted I.shift i y)) from funext (fun i=>by grind),
      rat_sum_map_scale]
    grind
  rw [show p1Joint J I y=_ from funext e,show anchorSum (fun z=>I.normal*q z+
      ((tipList C).map fun i=>A.uniformEdge I.shift i y z).sum/p)=I.normal*U+(v/2)*t.sum/p from by
    unfold anchorSum
    rw [rat_sum_map_add,rat_sum_map_scale]
    exact congrArg (I.normal*U+·) z]
  have mm : I.normal=(V.ordinary:Rat)/p := rfl
  rw [mm,m,hp]
  have nn := Rat.mul_inv_cancel (n:Rat) (Rat.ne_of_gt np)
  have vv := Rat.mul_inv_cancel v (Rat.ne_of_gt vp)
  have tt := Rat.mul_inv_cancel (2:Rat) (by decide)
  simp only [Rat.div_def,Rat.inv_mul_rev,Rat.mul_add]
  grind

end BHPT.AtomPrep.Parity.Volume
