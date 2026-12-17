module
public import BHPT.PathCaseAP1Loss
public import BHPT.PathCaseAGeometryScale

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Decomp Coins Nibble Binary AtomDecomposition PathCase.PTilt TerminalMoments

variable {v g c K w n A : Nat} {F : Family g} {D : AtomDecomposition F K}
    {limit : Fin g→Nat} {H : List (HubPlacement v g)} {b M : Rat} {P : LoadProfile v}

theorem path_flux_sum_cap (L : RosterJointBook H n A b M P) (I : Input v)
    (Q : PathJointBook L I) (y : Fin v) :
    anchorSum (pathFlux (L.law none) I y)≤(v:Rat)*(M+b/2) := by
  unfold anchorSum
  apply Rat.le_trans (b:=((List.finRange v).map fun _=>M+b/2).sum) _ (by rw [rat_sum_const,List.length_finRange];exact Rat.le_refl)
  apply rat_sum_map_le
  intro z _
  have e := (Q.bounds none y z).2
  have f := (Q.bounds none z y).2
  rw [Q.exactLaw] at e f
  unfold pathFlux
  simp only [Rat.div_def]
  have c := Rat.mul_inv_cancel (2:Rat) (by decide)
  grind


theorem path_link_volume_fee (L : RosterJointBook H n A b M P) (I : Input v)
    (Q : PathJointBook L I) (y : Fin v)
    (M1 : 1≤M+b/2) (cost : D.Costed w v limit)
    (w0 : 0<w) (l : Nat) (l0 : 0<l) (lower : ∀ i,l≤limit i)
    (guests : g≤2*v) (G U : Nat) (G0 : 0<G)
    (volume : G*U≤g*v) :
    ((U:Rat)+linkCharge D)*(2*anchorSum (pathFlux (L.law none) I y))/((v:Rat)*(v:Rat))≤
      (4*(M+b/2)/(G:Rat)+2*(M+b/2)/(w:Rat)/(l:Rat))*(v:Rat) := by
  let p := M+b/2
  let Z := 2*anchorSum (pathFlux (L.law none) I y)
  let N : Rat := v
  let h := linkCharge D
  have s := path_flux_sum_cap L I Q y
  have p0 : 0≤p := Rat.le_trans (by decide) M1
  have vp : 0<N := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have gp : 0<(G:Rat) := Rat.natCast_pos.mpr G0
  have ip := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos vp vp))
  have iv := Rat.le_of_lt vp
  have h0 : 0≤h := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have H₀ := Rat.add_nonneg (Rat.natCast_nonneg (a:=U)) h0
  have zHi : Z≤2*(N*p) := Rat.mul_le_mul_of_nonneg_left s (by decide)
  have H := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left zHi H₀) ip
  have lin := secondary_degree_fee cost w0 l l0 lower guests y p0
  change h*(2*(N*p))/(N*N) ≤ (2*p/(w:Rat)/(l:Rat))*N at lin
  have vol := Rat.natCast_le_natCast.mpr volume
  have gs := Rat.natCast_le_natCast.mpr guests
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at vol gs
  have vv : (G:Rat)*(U:Rat)≤2*N*N := Rat.le_trans vol (Rat.mul_le_mul_of_nonneg_right gs iv)
  have j := Rat.mul_le_mul_of_nonneg_right vv (Rat.le_of_lt (Rat.inv_pos.mpr gp))
  have gi := Rat.mul_inv_cancel (G:Rat) (Rat.ne_of_gt gp)
  have ni := Rat.mul_inv_cancel N (Rat.ne_of_gt vp)
  have vul : (U:Rat)≤2*N*N*(G:Rat)⁻¹ := by
    rwa [Rat.mul_comm (G:Rat),Rat.mul_assoc,gi,Rat.mul_one] at j
  have f := Rat.mul_le_mul_of_nonneg_right vul
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.mul_nonneg iv p0)) ip)
  have up : (U:Rat)*(2*(N*p))/(N*N)≤(4*p/(G:Rat))*N := by
    have calc1 : 2*N*N*(G:Rat)⁻¹ * (2*(N*p)*(N*N)⁻¹) = (4*p/(G:Rat))*N := by
      simp only [Rat.div_def,Rat.inv_mul_rev]
      calc
        _ = (N*N⁻¹)*(N*N⁻¹)*(4*p*(G:Rat)⁻¹*N) := by grind
        _ = _ := by rw [ni,Rat.one_mul,Rat.one_mul]
    rw [calc1] at f
    simpa only [Rat.div_def,Rat.mul_assoc] using f
  change ((U:Rat)+h)*Z/(N*N) ≤ (4*p/(G:Rat)+2*p/(w:Rat)/(l:Rat))*N
  apply Rat.le_trans H
  simp only [Rat.div_def,Rat.add_mul] at up lin ⊢
  exact rat_add_le up lin

theorem path_geometry_small (L : RosterJointBook H n A b M P) (I : Input v)
    (Q : PathJointBook L I) (y : Fin v)
    (M1 : 1≤M+b/2) (cost : D.Costed w v limit)
    (w0 : 0<w) (l : Nat) (lower : ∀ i,l≤limit i)
    (guests : g≤2*v) (U D₀ C j : Nat) (a : Rat) (a0 : 0<a)
    (lBig : natCeil (256*(M+b/2)/a)≤l)
    (volume : natCeil (256*(M+b/2)/a)*U≤g*v)
    (exc : A*D₀≤2^(C*(v.log2.log2+1)^j))
    (large : pathDegreeSparseCutoff C j (6*(M+b/2)) (a/64)≤v)
    (room : 64≤a*(v:Rat)) :
    1+6*(M+b/2)*((A*D₀:Nat):Rat)+
      ((U:Rat)+linkCharge D)* (2*anchorSum (pathFlux (L.law none) I y))/((v:Rat)*(v:Rat)) ≤
      a*(v:Rat)/16 := by
  let p := M+b/2
  let G := natCeil (256*p/a)
  have p0 : 0<p := by change 1≤p at M1; grind
  have pp : 0<256*p/a :=
    Rat.mul_pos (Rat.mul_pos (by decide) p0) (Rat.inv_pos.mpr a0)
  have e := (natCeil_between (256*p/a) (Rat.le_of_lt pp)).1
  have G0 : 0<G := Rat.natCast_pos.mp (show (0:Rat)<(G:Rat) from by change 256*p/a≤(G:Rat) at e; grind)
  have l0 : 0<l := Nat.lt_of_lt_of_le G0 lBig
  have lin := path_link_volume_fee L I Q y M1 cost w0 l l0 lower guests G U G0 volume
  have Gi := Rat.mul_inv_cancel (G:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr G0))
  have li := Rat.mul_inv_cancel (l:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr l0))
  have wi := Rat.mul_inv_cancel (w:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr w0))
  have s := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt a0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a0)] at s
  have Ginv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr G0))
  have lInv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr l0))
  have wInv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr w0))
  have s' := Rat.mul_le_mul_of_nonneg_right s Ginv
  change 256*p*(G:Rat)⁻¹≤(G:Rat)*a*(G:Rat)⁻¹ at s'
  rw [show (G:Rat)*a*(G:Rat)⁻¹=a from by rw [Rat.mul_comm (G:Rat),Rat.mul_assoc,Gi,Rat.mul_one]] at s'
  have lg := Rat.natCast_le_natCast.mpr lBig
  have lp := Rat.mul_le_mul_of_nonneg_right lg (Rat.le_of_lt a0)
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans s lp) lInv
  rw [show (l:Rat)*a*(l:Rat)⁻¹=a from by rw [Rat.mul_comm (l:Rat),Rat.mul_assoc,li,Rat.mul_one]] at t
  have w1 : (1:Rat)≤(w:Rat) := Rat.natCast_le_natCast.mpr w0
  have wSmall := Rat.mul_le_mul_of_nonneg_right w1 wInv
  rw [Rat.one_mul,wi] at wSmall
  have beta := Rat.mul_le_mul_of_nonneg_right wSmall
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt p0)) lInv)
  have beta' : 2*p*(w:Rat)⁻¹*(l:Rat)⁻¹≤2*p*(l:Rat)⁻¹ := by grind
  have b : 4*p/(G:Rat)+2*p/(w:Rat)/(l:Rat)≤a/32 := by
    simp only [Rat.div_def]
    have d := Rat.mul_inv_cancel (32:Rat) (by decide)
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<32)
    grind
  have gg := Rat.mul_le_mul_of_nonneg_right b (Rat.natCast_nonneg (a:=v))
  have exp := path_degree_sparse_fee C j
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt p0)) (Rat.mul_pos a0 (by decide +kernel : (0:Rat)<(64:Rat)⁻¹))
    large exc
  have hh := Rat.le_trans lin gg
  simp only [Rat.div_def] at exp hh ⊢
  have u := Rat.mul_inv_cancel (64:Rat) (by decide)
  have t16 := Rat.mul_inv_cancel (16:Rat) (by decide)
  have t32 := Rat.mul_inv_cancel (32:Rat) (by decide)
  apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<64)
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
