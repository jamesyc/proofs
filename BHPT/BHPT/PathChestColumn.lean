module
public import BHPT.PathChestRow

@[expose] public section

/-! Guest-side loss counted from the two opposite projections of the
physical table. Even in a previously eligible fibre the same guest
can be used at most once. -/
namespace BHPT.PathCase
open SmallCore
variable {b j : Nat} {C : Chest b j} {L : List (Triangle b)}

namespace Chest

def activeLink (C : Chest b j) (g : Fin j) (r : Triangle b) :=
  decide (C.openSlot [] r (g,r.z) ∧ (g,r.z) ∈ C.pending)

def projection (C : Chest b j) (s : Bool) (g : Fin j) (x : Fin b)
    (r : Triangle b) := C.activeLink g r && through s x r

def eligible (C : Chest b j) (L : List (Triangle b)) (a : Fin j × Fin b) :=
  (fibre L a.2).filter fun t => decide (C.openSlot [] t a)

theorem col_unit_fee (C : Chest b j) (L : List (Triangle b)) (a : Fin j × Fin b)
    (s : Bool) (r : Triangle b) :
    C.unitFee (C.colAlarm L a s) r ≤
      (C.eligible L a).countP (fun t => C.projection s a.1 (t.endAt s) r) := by
  let q := C.colAlarm L a s
  let test := fun x : Fin j × Fin b => q.hit (r.atRow x.1)
  have nd : (C.front r).Nodup := (C.pending_nodup.filter _).filter _
  have inject : ((C.front r).map Prod.fst).Nodup :=
    col_index nd (fun _ ht => (List.mem_filter.mp ht).1)
  have small : (C.front r).countP test ≤ 1 := count_le_one_on _ Prod.fst inject a.1 _
    (fun _ _ h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
  change (C.front r).countP test ≤ _
  by_cases zero : (C.front r).countP test = 0
  · simp [zero]
  have nonempty : ((C.front r).filter test) ≠ [] := by
    intro h
    rw [List.countP_eq_length_filter,h] at zero
    exact zero rfl
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨xf,ht⟩ := List.mem_filter.mp hx
  obtain ⟨xj,xfree⟩ := List.mem_filter.mp xf
  have hg : x.1 = a.1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ht).1
  have hz := (mem_jobs.mp xj).2
  have key : x = (a.1,r.z) := Prod.ext hg hz
  have active : C.activeLink a.1 r = true := by
    unfold activeLink
    rw [←key]
    exact decide_eq_true ⟨of_decide_eq_true xfree,(mem_jobs.mp xj).1⟩
  have dy : C.colMask L a s r = true := (Bool.and_eq_true_iff.mp ht).2
  obtain ⟨t,th,good⟩ := List.any_eq_true.mp dy
  obtain ⟨free,eq⟩ := of_decide_eq_true good
  have he : t ∈ C.eligible L a := List.mem_filter.mpr ⟨th,decide_eq_true free⟩
  have m : t ∈ (C.eligible L a).filter (fun t => C.projection s a.1 (t.endAt s) r) :=
    List.mem_filter.mpr ⟨he, Bool.and_eq_true_iff.mpr ⟨active,beq_iff_eq.mpr eq.symm⟩⟩
  rw [List.countP_eq_length_filter (l:=C.eligible L a)]
  exact Nat.le_trans small (List.length_pos_of_mem m)

theorem fee_col (C : Chest b j) (L : List (Triangle b)) (a : Fin j × Fin b)
    (s : Bool) (k A : Nat)
    (proj : ∀ x, L.countP (C.projection s a.1 x) ≤ k)
    (cover : (C.eligible L a).length ≤ A) :
    mass (List.finRange b) (C.fee L (C.colAlarm L a s)) ≤ A*k := by
  rw [full_fee]
  have h : mass L (C.unitFee (C.colAlarm L a s)) ≤ mass L
      (fun r => (C.eligible L a).countP (fun t => C.projection s a.1 (t.endAt s) r)) :=
    DegreeLedger.sum_map_le _ _ _ (fun r _ => C.col_unit_fee L a s r)
  simp only [Rect.as_mass] at h
  rw [Monitor.interchange L (C.eligible L a)
    (fun r t => if C.projection s a.1 (t.endAt s) r then 1 else 0)] at h
  have w : mass (C.eligible L a) (fun t => L.countP (C.projection s a.1 (t.endAt s))) ≤
      mass (C.eligible L a) (fun _ => k) :=
    DegreeLedger.sum_map_le _ _ _ (fun t _ => proj _)
  rw [mass_const] at w
  simp only [Rect.as_mass] at w
  rw [Nat.mul_comm A]
  exact Nat.le_trans h (Nat.le_trans w (Nat.mul_le_mul_left _ cover))

end Chest
end BHPT.PathCase
