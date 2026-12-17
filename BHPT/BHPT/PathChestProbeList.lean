module
public import BHPT.PathChestPhysicalCut

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

/-! The raw transport required from the preceding stages is
enumerated by one finite list. The unmarked case is the 8-link
test, the marked case uses at most 7 links and one mask. -/

def guests (j : Nat) := none :: (List.finRange j).map some

theorem guest_mem (g : Option (Fin j)) : g ∈ guests j := by
  cases g <;> simp [guests]

theorem guest_length (j : Nat) : (guests j).length = j+1 := by
  simp [guests]

def inventory (b j : Nat) := grid (guests j) (queries (List.finRange b))

theorem in_inventory (g : Option (Fin j)) (B : List (Site b)) (h : Admissible c B) :
    (g,c,B) ∈ inventory b j := by
  refine grid_mem.mpr ⟨guest_mem _,grid_mem.mpr ⟨colours_all _,?_⟩⟩
  have sub : B ⊆ sites (List.finRange b) := by intro x _;simp [at_site]
  exact (ShortWords.mem_words _ _ _).mpr ⟨h.1,sub⟩

theorem inventory_length (size : j ≤ b) (big : 10 ≤ b) :
    (inventory b j).length ≤ b^15 := by
  rw [inventory,grid_size,guest_length,queries,grid_size]
  have s : (sites (List.finRange b)).length+1 ≤ 4*b := by
    rw [site_size,List.length_finRange];omega
  calc
    _ ≤ (2*b)*(3*(4*b)^8) := Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_left _ (Nat.le_trans (ShortWords.cardinal _ _) (Nat.pow_le_pow_left s _)))
    _ = 393216*b^9 := by rw [Nat.mul_pow,Nat.pow_succ b 8];grind
    _ ≤ b^6*b^9 := Nat.mul_le_mul_right _ (Nat.le_trans
      (by decide : 393216 ≤ 10^6) (Nat.pow_le_pow_left big _))
    _ = b^15 := (Nat.pow_add b 6 9).symm

def initialTest (C : Chest b j) (p : Rat) (δ : Role → Rat) (t : Nat)
    (w : Option (Fin j) × Role × List (Site b)) : Prop :=
  ∀ ok : Admissible w.2.1 w.2.2, match w.1 with
  | none =>
    let T := original C w.2.1 w.2.2 ok
    Near (T.raw C) (((2^T.poles.length:Nat):Rat)*(p^w.2.2.length*(b:Rat)))
      (((2*t:Nat):Rat)⁻¹*b)
  | some i =>
    w.2.2.length ≤ 7 →
    let T := mixedProbe C i w.2.1 w.2.2 ok
    Near (T.raw C) (((2^T.poles.length:Nat):Rat)*(p^w.2.2.length*(δ w.2.1*b)))
      (((2*t:Nat):Rat)⁻¹*b)

theorem inventory_exact {t : Nat} :
    (∀ w ∈ inventory b j, initialTest C p δ t w) ↔
      RawLinks C p t ∧ MixedLinks C p δ t := by
  constructor
  · intro h
    exact ⟨fun _ B ok => h _ (in_inventory none B ok) ok,
      fun i _ B ok => h _ (in_inventory (some i) B ok) ok⟩
  rintro ⟨a,k⟩ ⟨g,c,B⟩ _ ok
  cases g with
  | none => exact a c B ok
  | some i => exact k i c B ok


end BHPT.PathCase.Engine.Measure
