module
public import BHPT.SmallCoreHeavyRawRoster

@[expose] public section

/-! Compare the exact rational heavy rank bins and translate the
coordinate loads to the original hosts. No rounded rank width or
auxiliary regular ledger is used. -/
namespace BHPT.SmallCore.Heavy.Raw
open SafePairs DiffuseOwner

/-- The same floor operation as VL, not integer division by the
rounded bin width. -/
def pileClass (u : Nat) (width : Rat) : Int := ((u:Rat)/width).floor

theorem pile_class_spread (u v : Nat) (width : Rat) (positive : 0<width)
    (same : pileClass u width=pileClass v width) :
    (u:Rat)<(v:Rat)+width ∧ (v:Rat)<(u:Rat)+width := by
  have bounds (a : Nat) :
      ((pileClass a width):Rat)*width≤(a:Rat) ∧
        (a:Rat)<(((pileClass a width):Rat)+1)*width := by
    have lo := Rat.floor_le ((a:Rat)/width)
    have hi := Rat.lt_floor_add_one ((a:Rat)/width)
    rw [Rat.intCast_add,Rat.intCast_one] at hi
    have l := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt positive)
    have h := Rat.mul_lt_mul_of_pos_right hi positive
    rw [Rat.div_mul_cancel (Rat.ne_of_gt positive)] at l h
    exact ⟨l,h⟩
  obtain ⟨l,h⟩ := bounds u
  obtain ⟨m,k⟩ := bounds v
  rw [←same] at m k
  rw [Rat.add_mul,Rat.one_mul] at h k
  constructor <;> grind

variable {b : Nat} (F : Family b) (θ : Rat) (n r : Nat)
    (count : ∀ i,(heavyList (F i) θ n).length=r)

def rankClass (i : Fin b) (j : Fin r) : Int :=
  pileClass (weight F θ n r count i j) (θ*θ*(n:Rat))

theorem same_rank_spread (θ0 : 0<θ) (n0 : 0<n) (i k : Fin b) (j : Fin r)
    (same : rankClass F θ n r count i j=rankClass F θ n r count k j) :
    (weight F θ n r count i j:Rat)<(weight F θ n r count k j:Rat)+θ*θ*(n:Rat) ∧
      (weight F θ n r count k j:Rat)<(weight F θ n r count i j:Rat)+θ*θ*(n:Rat) :=
  pile_class_spread _ _ _ (Rat.mul_pos (Rat.mul_pos θ0 θ0) (Rat.natCast_pos.mpr n0)) same

def guestMass (i : Fin b) : Rat :=
  rowMass (List.finRange r) (fun j => (weight F θ n r count i j:Rat))

/-- At a fixed host and rank, read the actual original guest's
heavy weight, using the inverse of the paper's offset placement. -/
def hostMass (size : 2^r≤b) (x : Fin b) : Rat :=
  rowMass (List.finRange r) (fun j => (weight F θ n r count (owner size x j) j:Rat))

theorem physical_rank_owner (size : 2^r≤b) (x i : Fin b) (j : Fin r) :
    (rawRoster F θ n r count).host size i j=x ↔ i=owner size x j := by
  change translated size i j=x ↔ i=owner size x j
  constructor
  · intro h
    exact translate_owner_inj size j (h.trans (owner_maps size x j).symm)
  · intro h
    rw [h,owner_maps]

private theorem rank_sum_spread {r : Nat} (u v : Fin r→Rat) (w : Rat)
    (price : ∀ j,u j≤v j+w ∧ v j≤u j+w) :
    rowMass (List.finRange r) u≤rowMass (List.finRange r) v+w*(r:Rat) ∧
    rowMass (List.finRange r) v≤rowMass (List.finRange r) u+w*(r:Rat) := by
  have a := rowMass_le (List.finRange r) u (fun j => v j+w) (fun j _ => (price j).1)
  have b := rowMass_le (List.finRange r) v (fun j => u j+w) (fun j _ => (price j).2)
  rw [rowMass_add,rowMass_const,List.length_finRange] at a b
  exact ⟨a,b⟩

include count in
private theorem rank_width_bound (θ0 : 0<θ) (n0 : 0<n) (reference : Fin b)
    (enough : 2≤(F reference).size) (upper : (F reference).size≤2*n) :
    θ*θ*(n:Rat)*(r:Rat)≤2*θ*(n:Rat) := by
  have bound := Rat.mul_le_mul_of_nonneg_left
    (heavy_count_bound F θ n r count reference n0 θ0 enough upper)
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos θ0 θ0) (Rat.natCast_pos.mpr n0)))
  have cancel : θ*θ*(n:Rat)*(2/θ)=2*θ*(n:Rat) := by
    calc
      _ = (2/θ*θ)*θ*(n:Rat) := by rw [Rat.mul_comm _ (2/θ),←Rat.mul_assoc,←Rat.mul_assoc]
      _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt θ0)]
  rw [cancel] at bound
  exact bound

theorem host_mass_stable (size : 2^r≤b) (θ0 : 0<θ) (n0 : 0<n)
    (reference x : Fin b) (enough : 2≤(F reference).size) (upper : (F reference).size≤2*n)
    (same : ∀ i j,rankClass F θ n r count i j=rankClass F θ n r count reference j) :
    hostMass F θ n r count size x≤guestMass F θ n r count reference+2*θ*(n:Rat) ∧
    guestMass F θ n r count reference≤hostMass F θ n r count size x+2*θ*(n:Rat) := by
  have p := rank_sum_spread
    (fun j => (weight F θ n r count (owner size x j) j:Rat))
    (fun j => (weight F θ n r count reference j:Rat)) (θ*θ*(n:Rat)) fun j =>
      have e := same_rank_spread F θ n r count θ0 n0 (owner size x j) reference j (same _ _)
      ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩
  have bound := rank_width_bound F θ n r count θ0 n0 reference enough upper
  exact ⟨Rat.le_trans p.1 (Rat.add_le_add_left.mpr bound),
    Rat.le_trans p.2 (Rat.add_le_add_left.mpr bound)⟩

/-- The same comparison for one actual guest, independent of offsets. -/
theorem guest_mass_stable (θ0 : 0<θ) (n0 : 0<n)
    (reference i : Fin b) (enough : 2≤(F reference).size) (upper : (F reference).size≤2*n)
    (same : ∀ j,rankClass F θ n r count i j=rankClass F θ n r count reference j) :
    guestMass F θ n r count i≤guestMass F θ n r count reference+2*θ*(n:Rat) ∧
    guestMass F θ n r count reference≤guestMass F θ n r count i+2*θ*(n:Rat) := by
  have p := rank_sum_spread (fun j => (weight F θ n r count i j:Rat))
    (fun j => (weight F θ n r count reference j:Rat)) (θ*θ*(n:Rat)) fun j =>
      have e := same_rank_spread F θ n r count θ0 n0 i reference j (same j)
      ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩
  have bound := rank_width_bound F θ n r count θ0 n0 reference enough upper
  exact ⟨Rat.le_trans p.1 (Rat.add_le_add_left.mpr bound),
    Rat.le_trans p.2 (Rat.add_le_add_left.mpr bound)⟩

end BHPT.SmallCore.Heavy.Raw
