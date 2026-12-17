module
public import BHPT.PhysicalTerminalColumns

@[expose] public section

/-! A single polynomial exponent accommodates the pressure,
ordinary, weighted terminal and marked witness menus. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble FamilyAnchorState AtomDecomposition Binary Expansion TerminalMoments

def jointPower (K : Nat) := 3*K+14

theorem mixed_size {v K c h : Nat} (v20 : 20≤v)
   (items : c≤v^4) (hubs : h≤v^3) :
    (v^(3+6+(3*K+1))+v^(2+3*K+11))+h+
    ((c+(v+(v+(v^2+(Edge.capacity v*8+v*h)))))+v^(3+(1+(1+(1+(2*K+(2+K)))))))+
    2*v≤v^(jointPower K) := by
  let R := 3*K+13
  have p : 0<v := by omega
  have maxv (i : Nat) (w : i≤R) := Nat.pow_le_pow_right p w
  have cap : Edge.capacity v≤v^2 := by
    have t := Edge.twice_capacity v
    have a := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    rw [Nat.pow_two]
    omega
  have a₁ := maxv (3+6+(3*K+1)) (by unfold R;omega)
  have a₂ := maxv (2+3*K+11) (by unfold R;omega)
  have a₃ := maxv (3+(1+(1+(1+(2*K+(2+K)))))) (by unfold R;omega)
  have a₄ := maxv 4 (by unfold R;omega)
  have a₅ := maxv 3 (by unfold R;omega)
  have a₆ := maxv 2 (by unfold R;omega)
  have a₇ := maxv 1 (by unfold R;omega)
  rw [Nat.pow_one] at a₇
  have hm := Nat.mul_le_mul_left v hubs
  rw [←Nat.pow_succ'] at hm
  have paid := Nat.mul_le_mul_right (v^R) v20
  change v*h≤v^4 at hm
  rw [show jointPower K=R+1 by rfl,@Nat.pow_succ' v R]
  omega

theorem unique_hub_count {v g : Nat} (H : List (HubPlacement v g)) (nd : (H.map hubKey).Nodup)
    (v2 : 2≤v) (guests : g≤2*v) : H.length≤v^3 := by
  have sub : H.map hubKey⊆FrozenOrigins.tailPairs g v := by
    intro x _
    exact FrozenOrigins.tail_pair_mem x.1 x.2
  have size := nd.length_le_of_subset sub
  rw [List.length_map,FrozenOrigins.tail_pairs_length] at size
  have lg := Nat.mul_le_mul_right v guests
  rw [Nat.mul_assoc] at lg
  have e := Nat.mul_le_mul_right (v*v) v2
  rw [show v^3=v*(v*v) by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]]
  omega

private theorem item_bound {L : List Nat} {x : Nat} (m : x∈L) : x≤L.sum := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with e|m
    · exact e.symm ▸ Nat.le_add_right _ _
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

def ticketCost (x : Rat) := natCeil (max x 0)

def constants (K c marks : Nat) (α ρ C F : Rat) : List Nat :=
  [48,2*K+2,2*marks,c,bulkCatalogueBound K α ρ,ticketCost (C^5*(α^3*C)),
    ticketCost (4*α^2*ρ⁻¹*ρ⁻¹),ticketCost (2*(2*F*(C+ρ⁻¹)^2)),ticketCost (2*α*ρ⁻¹),
    ticketCost (2*(24*Scaffold.gateCost C α ρ)),ticketCost ρ⁻¹,
    ticketCost (2*C^2),ticketCost (2*(24*C^4)),ticketCost (6*α/ρ),ticketCost (α^3*ρ⁻¹)]

theorem actual_constant {R : Nat} {L : List Nat} {x : Rat} (price : L.sum≤R)
    (mem : ticketCost x∈L) : x≤(R:Rat) := by
  have e : x≤max x 0 ∧ 0≤max x 0 := by rw [Rat.max_def];split <;> grind only
  exact Rat.le_trans e.1 (Rat.le_trans (natCeil_between _ e.2).1
    (Rat.natCast_le_natCast.mpr (Nat.le_trans (item_bound mem) price)))

theorem cubic_calibration {R D Q y : Nat} {x : Rat}
    (room : 48≤R) (deg : D≤R) (quota : Q≤R) (charged : y≤R) (base : x≤(R:Rat)) :
    48*D*Q≤R^3 ∧ x*((y:Rat)*(Q:Rat))≤((R^3:Nat):Rat) ∧
      x*(y:Rat)≤((R^3:Nat):Rat) ∧ x≤((R^3:Nat):Rat) ∧
      48*D≤R^3 ∧ 2*R≤R^3 := by
  have v : 0<R := by omega
  have high : R*R*R=R^3 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  have n : y*Q≤R*R := Nat.mul_le_mul charged quota
  have rr : R≤R*R := Nat.le_mul_of_pos_right R v
  have bind (u : Nat) (h : u≤R*R) : x*(u:Rat)≤((R^3:Nat):Rat) := by
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right base Rat.natCast_nonneg)
    rw [←Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (by rw [←high,Nat.mul_assoc];exact Nat.mul_le_mul_left _ h)
  have z := bind (y*Q) n
  rw [Rat.natCast_mul] at z
  have k : R*R≤R^3 := by rw [←high];exact Nat.le_mul_of_pos_right _ v
  exact ⟨by rw [←high];exact Nat.mul_le_mul (Nat.mul_le_mul room deg) quota,z,
    bind _ (Nat.le_trans charged rr),Rat.le_trans base (Rat.natCast_le_natCast.mpr (Nat.le_trans rr k)),
    Nat.le_trans (Nat.mul_le_mul room deg) k,Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) k⟩

end BHPT.AtomPrep.Decomp.Stage
