module
public import BHPT.SmallCoreSafePairPlan

@[expose] public section

/-! Exact weighted estimates for half-orientation and bucketed
fourteen-twenty-fifths rounding. Proofs apply to physical copy lists. -/
namespace BHPT.SmallCore.SafePairs
variable {α : Type}

def rowMass (L : List α) (w : α→Rat) : Rat := (L.map w).sum

theorem rowMass_const (L : List α) (v : Rat) : rowMass L (fun _ => v)=v*(L.length:Rat) := by
  induction L with
  | nil => simp [rowMass]
  | cons e L ih =>
    simp only [rowMass,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at ih ⊢
    rw [ih]
    grind

theorem rowMass_add (L : List α) (u w : α→Rat) :
    rowMass L (fun e => u e+w e)=rowMass L u+rowMass L w := by
  induction L with
  | nil => simp [rowMass,Rat.add_zero]
  | cons e L ih =>
    simp only [rowMass,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    grind

theorem rowMass_scale (L : List α) (u : α→Rat) (a : Rat) :
    rowMass L (fun e => a*u e)=a*rowMass L u := by
  induction L with
  | nil => simp [rowMass]
  | cons e L ih =>
    simp only [rowMass,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    grind

theorem rowMass_le (L : List α) (u w : α→Rat) (bound : ∀ e∈L,u e≤w e) :
    rowMass L u≤rowMass L w := by
  induction L with
  | nil => exact Rat.le_refl
  | cons e L ih =>
    have h := bound e List.mem_cons_self
    have t := ih (fun a ha => bound a (List.mem_cons_of_mem e ha))
    change u e+rowMass L u≤w e+rowMass L w
    grind

theorem rowMass_partition (L : List α) (q : α→Bool) (w : α→Rat) :
    rowMass L w=rowMass (L.filter q) w+rowMass (L.filter fun e => !q e) w := by
  induction L with
  | nil => simp [rowMass,Rat.add_zero]
  | cons e L ih =>
    cases h : q e <;>
      simp only [rowMass,List.map_cons,List.sum_cons,List.filter_cons,h,ite_true,ite_false,
        Bool.false_eq_true,Bool.not_false,Bool.not_true] at ih ⊢ <;> grind

/-- The small-role bound has no degree-proportional error. -/
theorem first_kind_weight (L : List α) (q : α→Bool) (w : α→Rat)
    (unit : ∀ e∈L,(12:Rat)/25≤w e ∧ w e≤(13:Rat)/25)
    (counts : (L.filter fun e => !q e).length ≤ (L.filter q).length+1) :
    rowMass (L.filter fun e => !q e) (fun e => w e+(1:Rat)/25)
      ≤ (14:Rat)/25 * rowMass L w + (168:Rat)/625 := by
  let F := L.filter q
  let C := L.filter (fun e => !q e)
  have fc : (C.length:Rat)≤(F.length:Rat)+1 := by
    have h : C.length≤F.length+1 := counts
    exact (by simpa only [Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h)
  have lo : (12:Rat)/25*(F.length:Rat)≤rowMass F w := by
    rw [←rowMass_const]
    exact rowMass_le F _ _ (fun e em => (unit e ((List.mem_filter.mp em).1)).1)
  have hi : rowMass C w≤(13:Rat)/25*(C.length:Rat) := by
    rw [←rowMass_const]
    exact rowMass_le C _ _ (fun e em => (unit e ((List.mem_filter.mp em).1)).2)
  have sum := rowMass_partition L q w
  change rowMass L w=rowMass F w+rowMass C w at sum
  change rowMass C (fun e => w e+(1:Rat)/25)≤_
  rw [rowMass_add,rowMass_const,sum]
  grind

/-- If retained cardinality approximates a fixed fraction to one copy,
the bucket weight is controlled without independent endpoint choices. -/
theorem bucket_weight (L : List α) (q : α→Bool) (w : α→Rat) (origin : Rat)
    (unitOrigin : 0≤origin ∧ origin≤1)
    (range : ∀ e∈L,origin≤w e ∧ w e≤origin+(1:Rat)/1000)
    (count : ((L.filter q).length:Rat)≤(14:Rat)/25*(L.length:Rat)+1) :
    rowMass (L.filter q) w≤(14:Rat)/25*rowMass L w+1+(1:Rat)/1000*(L.length:Rat) := by
  let K := L.filter q
  have cSmall : (K.length:Rat)≤(L.length:Rat) :=
    Rat.natCast_le_natCast.mpr (List.length_filter_le q L)
  have a : rowMass K w≤(origin+(1:Rat)/1000)*(K.length:Rat) := by
    rw [←rowMass_const]
    exact rowMass_le K _ _ (fun e em => (range e ((List.mem_filter.mp em).1)).2)
  have b : origin*(L.length:Rat)≤rowMass L w := by
    rw [←rowMass_const]
    exact rowMass_le L _ _ (fun e em => (range e em).1)
  have cc : (K.length:Rat)≤(14:Rat)/25*(L.length:Rat)+1 := count
  have u := Rat.mul_le_mul_of_nonneg_left cc unitOrigin.1
  have v := Rat.mul_le_mul_of_nonneg_left cSmall (by grind : (0:Rat)≤1/1000)
  have z := Rat.mul_le_mul_of_nonneg_left b (by grind : (0:Rat)≤14/25)
  grind

open BipartiteCopies

theorem quota_counts {d c : Nat}
    (lo : floorWeight (14*d) 25≤c) (hi : c≤ceilWeight (14*d) 25)
    (subset : c≤d) :
    (14:Rat)/25*(d:Rat)-1≤(c:Rat) ∧ (c:Rat)≤(14:Rat)/25*(d:Rat)+1 ∧
    ((d-c:Nat):Rat)≤(14:Rat)/25*(d:Rat)+1 := by
  have f := (weight_interval (14*d) 25 (by decide)).1
  have a := (weight_interval (14*d) 25 (by decide)).2
  have b := (weight_width (14*d) 25).2
  have q : 14*d≤25*c+25 := by omega
  have r : 25*c≤14*d+25 := by omega
  have s : 25*(d-c)≤14*d+25 := by omega
  have qc := Rat.natCast_le_natCast.mpr q
  have rc := Rat.natCast_le_natCast.mpr r
  have sc := Rat.natCast_le_natCast.mpr s
  push_cast at qc rc sc
  grind

end BHPT.SmallCore.SafePairs
