module
public import BHPT.PathChestReceiptSupport

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

/-! One simultaneous menu. Each fixed slot has one baseline and
one test per guest.  The comparison with the baseline pays for the
entire complementary list, including the absorber itself. -/

def flag (C : Chest b j) : Option (Fin j) → Role → Fin b → Bool
  | none, _, _ => true
  | some i, c, x => mark C i c x

def chance (δ : Role → Rat) : Option (Fin j) → Role → Rat
  | none, _ => 1
  | some _, c => δ c

def restrict (O : List (Fin b)) (c : Role) (d : Trio b) :=
  decide (Round.corner d c.next ∈ O ∧ Round.corner d c.prev ∈ O)

def coloursOpen (C : Chest b j) (g : Option (Fin j)) (c : Role) (d : Trio b) :=
  flag C g c.next (Round.corner d c.next) && flag C g c.prev (Round.corner d c.prev)

def scanOpen (C : Chest b j) (O : List (Fin b)) (g : Option (Fin j))
    (c : Role) (d : Trio b) :=
  restrict O c d && coloursOpen C g c d

def marked (C : Chest b j) (g : Option (Fin j)) (c : Role) (x : Fin b) (D : List (Trio b)) :=
  D.countP (rootFlag c x (coloursOpen C g c))

def visible (C : Chest b j) (O : List (Fin b)) (g : Option (Fin j))
    (c : Role) (x : Fin b) (D : List (Trio b)) :=
  D.countP (rootFlag c x (scanOpen C O g c))

def ray (C : Chest b j) (O : List (Fin b)) (g : Option (Fin j))
    (c : Role) (x : Fin b) := row c x (scanOpen C O g c)

def menu (C : Chest b j) (O : List (Fin b)) : List (Check b) :=
  (grid (guests j) (sites (List.finRange b))).map (fun z => ray C O z.1 z.2.1 z.2.2)

theorem present_ray (C : Chest b j) (O : List (Fin b)) (g : Option (Fin j))
    (c : Role) (x : Fin b) : ray C O g c x ∈ menu C O :=
  List.mem_map.mpr ⟨(g,c,x),grid_mem.mpr ⟨guest_mem _,by simp [at_site]⟩,rfl⟩

theorem proper (C : Chest b j) (part : (I++O).Perm (List.finRange b)) :
    ∀ q ∈ menu C O, Clean (I++O) q := by
  intro q h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact row_clean part _

theorem short (C : Chest b j) (part : (I++O).Perm (List.finRange b))
    (big : 10 ≤ b) (small : j ≤ b) :
    (menu C O).length ≤ (I++O).length^9 := by
  rw [menu,List.length_map,grid_size,guest_length,site_size,part.length_eq,List.length_finRange]
  calc
    (j+1)*(3*b) ≤ (2*b)*(3*b) := Nat.mul_le_mul_right _ (by omega)
    _ = 6*b^2 := by rw [Nat.pow_two];grind
    _ ≤ b^7*b^2 := Nat.mul_le_mul_right _ (Nat.le_trans
      (by decide : 6 ≤ 10^7) (Nat.pow_le_pow_left big _))
    _ = b^9 := (Nat.pow_add b 7 2).symm

theorem visible_read (nd : (bill D).Nodup) :
    recorded D (ray C O g c x) = (visible C O g c x D:Rat) :=
  exact_row _ nd

theorem tag_rotated (c : Role) (x y z : Fin b) :
    scanOpen C O g c (rotate c x y z) =
      (decide (y ∈ O ∧ z ∈ O) && (flag C g c.next y && flag C g c.prev z)) := by
  cases c <;> rfl

end BHPT.PathCase.Engine.Measure
