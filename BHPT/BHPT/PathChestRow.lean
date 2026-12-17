module
public import BHPT.PathChestMaskCuts

@[expose] public section

/-! Original menu fees expressed as small fixed-name projections.
No adaptive columns are counted in the hypotheses. -/

namespace BHPT.PathCase
open SmallCore
variable {b j : Nat}

theorem mass_flat {α β : Type} (f : α → List β) (g : β → Nat) (A : List α) :
    mass (A.flatMap f) g = mass A (fun a => mass (f a) g) := by
  induction A with
  | nil => simp [mass]
  | cons a A h => simp [mass] at h ⊢; exact h

theorem counts_flat {α β : Type} (f : α → List β) (g : β → Bool) (A : List α) :
    (A.flatMap f).countP g = mass A (fun a => (f a).countP g) := by
  simp only [Rect.as_mass,mass_flat]

theorem mass_congr {α : Type} {A : List α} {f g : α → Nat}
    (eq : ∀ a ∈ A, f a = g a) : mass A f = mass A g :=
  congrArg List.sum (List.map_congr_left eq)

theorem mass_le_count {α : Type} {A : List α} {f : α → Nat} (w : Nat)
    (p : α → Bool) (h : ∀ a ∈ A, f a ≤ if p a then w else 0) :
    mass A f ≤ w * A.countP p := by
  rw [Rect.as_mass,←mass_scale]
  apply DegreeLedger.sum_map_le
  intro a ha
  have k := h a ha
  cases v : p a <;> simpa [v] using k

namespace Chest
variable {C : Chest b j} {L : List (Triangle b)}

def front (C : Chest b j) (t : Triangle b) :=
  (C.jobs t.z).filter fun a => decide (C.openSlot [] t a)

def unitFee (C : Chest b j) (q : Probe b j) (t : Triangle b) :=
  (C.front t).countP fun a => q.hit (t.atRow a.1)

theorem full_fee (C : Chest b j) (L : List (Triangle b)) (q : Probe b j) :
    mass (List.finRange b) (C.fee L q) = mass L (C.unitFee q) := by
  rw [←Rect.perm_mass (partition_bins L Triangle.z),mass_flat]
  apply mass_congr
  intro z _
  unfold fee offers
  rw [counts_flat]
  apply mass_congr
  intro t ht
  have ez : t.z = z := (mem_fibre.mp ht).2
  rw [List.countP_map]
  change _ = ((C.jobs t.z).filter _).countP _
  rw [ez]
  rfl

theorem front_le (C : Chest b j) (t : Triangle b)
    (p q : (Fin j × Fin b) → Bool)
    (h : ∀ a ∈ C.front t, p a = true → q a = true) :
    (C.front t).countP p ≤ (C.jobs t.z).countP q := by
  have nd : ((C.front t).filter p).Nodup :=
    ((C.pending_nodup.filter _).filter _).filter _
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply nd.length_le_of_subset
  intro a ha
  obtain ⟨u,v⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp u).1,h a u v⟩

def rowContact (C : Chest b j) (t : Triangle b) (z : Fin b) : Nat :=
  (C.jobs z).countP (fun a => C.rowMask t a.1)

theorem row_unit_fee (C : Chest b j) (t r : Triangle b) (s : Bool) :
    C.unitFee (C.rowAlarm t s) r ≤
      if r.endAt s = t.endAt s then C.rowContact t r.z else 0 := by
  split
  next eq =>
    apply front_le
    intro a _ ha
    cases s <;> exact (Bool.and_eq_true_iff.mp ha).2
  next ne =>
    unfold unitFee
    have neg (a : Fin j × Fin b) : (C.rowAlarm t s).hit (r.atRow a.1) = false := by
      cases s <;> simp [rowAlarm,Probe.hit,Triangle.atRow,Triangle.endAt] at ne ⊢ <;> simp [ne]
    simp [neg]

def through (s : Bool) (x : Fin b) (r : Triangle b) := r.endAt s == x

def sameFibre (s : Bool) (x z : Fin b) (r : Triangle b) :=
  through s x r && (r.z == z)

theorem fibre_hit (P : C.Physical L) (s : Bool) (x z : Fin b) :
    L.countP (sameFibre s x z) ≤ 1 := by
  have eq : L.countP (sameFibre s x z) = (fibre L z).countP (through s x) := by
    simp only [fibre,List.countP_eq_length_filter,List.filter_filter]
    rfl
  rw [eq]
  exact count_le_one_on _ _ (P.fibre_end z s) x _ (fun _ _ e => beq_iff_eq.mp e)

/-- A single exceptional previous fibre may be charged in full. Here
we keep all three names (including the current fibre) in the worst-case
allowance. -/
theorem fee_row (P : C.Physical L) (t : Triangle b) (s : Bool) (r k A : Nat)
    (degree : L.countP (through s (t.endAt s)) ≤ r)
    (generic : ∀ z, z ≠ t.x → z ≠ t.y → z ≠ t.z → C.rowContact t z ≤ k)
    (total : ∀ z, C.rowContact t z ≤ A) :
    mass (List.finRange b) (C.fee L (C.rowAlarm t s)) ≤ r*k + 3*A := by
  let x := t.endAt s
  let q := fun u => sameFibre s x t.x u ||
    (sameFibre s x t.y u || sameFibre s x t.z u)
  have a := count_either L (sameFibre s x t.y) (sameFibre s x t.z)
  have c := count_either L (sameFibre s x t.x)
    (fun u => sameFibre s x t.y u || sameFibre s x t.z u)
  have small : L.countP q ≤ 3 := by
    have ux := fibre_hit P s x t.x
    have uy := fibre_hit P s x t.y
    have uz := fibre_hit P s x t.z
    unfold q
    omega
  rw [full_fee]
  let m := fun u => k*(if through s x u then 1 else 0)+A*(if q u then 1 else 0)
  have upper : mass L (C.unitFee (C.rowAlarm t s)) ≤ mass L m := by
    apply DegreeLedger.sum_map_le
    intro u _
    apply Nat.le_trans (row_unit_fee C t u s)
    by_cases e : u.endAt s = x
    · have hit : through s x u = true := beq_iff_eq.mpr e
      change (if u.endAt s = x then C.rowContact t u.z else 0) ≤ _
      rw [ite_eq_left e]
      by_cases bad : q u = true
      · have g := total u.z
        simp [m,hit,bad]
        omega
      · have other : u.z ≠ t.x ∧ u.z ≠ t.y ∧ u.z ≠ t.z := by
          simp [q,sameFibre,hit] at bad
          exact ⟨bad.1,bad.2.1,bad.2.2⟩
        simpa [m,hit,bad] using generic u.z other.1 other.2.1 other.2.2
    · change (if u.endAt s = x then C.rowContact t u.z else 0) ≤ _
      simp [e]
  unfold m at upper
  rw [mass_add,mass_scale,mass_scale,←Rect.as_mass,←Rect.as_mass] at upper
  refine Nat.le_trans upper ?_
  rw [Nat.mul_comm r,Nat.mul_comm 3]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ degree) (Nat.mul_le_mul_left _ small)

end Chest
end BHPT.PathCase
