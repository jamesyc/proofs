module
public import BHPT.PathCaseAOldChargePaid
public import BHPT.PhysicalRails

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage Coins Nibble FamilyAnchorState PinMerge AtomDecomposition
variable {v g K w l : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v)

theorem path_run_fresh_width (w0 : 0<w) (l0 : 0<l) (i : Fin g) :
    (S.D i).newOrder.length≤freshWidth v w l := by
  have prod := Nat.mul_le_mul_left (8*w) (Nat.mul_le_mul_right (S.D i).newOrder.length (S.priced i).ordinary)
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) w0) l0)).mpr
  rw [Nat.mul_comm,Nat.mul_assoc]
  exact Nat.le_trans prod (S.priced i).newWeighted

private theorem div_succ_bound (a b : Nat) (p : 0<b) : a≤(a/b+1)*b := by
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/b)]
  have z := Nat.div_add_mod a b
  have t := Nat.mod_lt a p
  omega

theorem path_run_pair_rooms (pair cap b : Nat) (p0 : 0<pair) : cap+b≤railPairs pair cap b*pair :=
  div_succ_bound _ _ p0

theorem path_run_hosts (w0 : 0<w) (l0 : 0<l) (few : g≤2*v) (cap : Nat) (cap0 : 0<cap) :
    Series (fun i => 2*(S.D i).linkCount+(S.D i).newOrder.length)≤railHosts v w l cap*cap := by
  have t := series_le (fun i=>2*(S.D i).linkCount+(S.D i).newOrder.length)
    (fun _=>5*freshWidth v w l) (fun i=>by have a := S.path_run_fresh_width w0 l0 i
                                           have b := (S.sound i).link_bound
                                           omega)
  rw [series_flat] at t
  exact Nat.le_trans (Nat.le_trans t (Nat.mul_le_mul_right _ few)) (div_succ_bound _ _ cap0)

theorem path_run_anchor_charge (i : Fin g) (x : Fin (W.family i).order) (m : x∈(S.D i).newOrder) :
    anchorCharge S.D i x≤topCut w K v+1 := by
  rw [anchorCharge,ite_eq_left m]
  apply Nat.add_le_add_right
  apply Nat.le_trans ((S.sound i).link_degree_le x)
  apply S.cap
  intro h
  exact (S.sound i).new_not_old m (List.mem_append_left _ ((S.sound i).hubsInside h))

/-- The P scaffold forces two additional old parent sites. Its width
therefore uses the actual skeleton allowance h+3, not the leaf h+1. -/
def pathRailWidth (v w K l r D pair cap b : Nat) : Nat :=
  freshWidth v w l+(4*(hubQuota w K v+3)+7)*(D+1)^r+
    2*railPairs pair cap b+2*(cap+b)+railHosts v w l cap

theorem path_run_rail_width (w0 : 0<w) (l0 : 0<l) (r D pair cap b : Nat) (i : Fin g) :
    (S.D i).newOrder.length+((S.D i).skeleton.length+7)*(D+1)^r+
      2*railPairs pair cap b+2*(cap+b)+railHosts v w l cap ≤ pathRailWidth v w K l r D pair cap b := by
  have sk : (S.D i).skeleton.length≤4*(hubQuota w K v+3) :=
    Nat.le_trans (S.plans i).skeleton_bound (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (S.priced i).hubCount _))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (S.path_run_fresh_width w0 l0 i) (Nat.mul_le_mul_right _ (Nat.add_le_add_right sk _))) _) _) _

end BHPT.AtomPrep.Parity.Program
