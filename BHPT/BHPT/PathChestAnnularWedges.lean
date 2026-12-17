module
public import BHPT.PathChestMarkedRemainder

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

/-! Count the *unoriented menu of opportunities* for a prescribed
slot using one test on each successive side. The graph here has
already been oriented; no independence of the chosen triangles is
used. -/

def leg (E : ArcStock b) (C : Chest b j) (g : Option (Fin j))
    (c : Role) (B : List (Site b)) (x : Fin b) :=
  flag C g c x && canSee E c B x

def cells (E : ArcStock b) (C : Chest b j) (g : Option (Fin j))
    (c : Role) (x y z : Fin b) :=
  boundary E c x y z && (flag C g c.next y && flag C g c.prev z)

def stem (E : ArcStock b) (C : Chest b j) (g : Option (Fin j)) (c : Role) (x : Fin b) :=
  leg E C g c.next [(c,x)]

def cap (E : ArcStock b) (C : Chest b j) (g : Option (Fin j)) (c : Role)
    (x y : Fin b) := leg E C g c.prev [(c,x),(c.next,y)]

def wedgeCount (E : ArcStock b) (C : Chest b j) (g : Option (Fin j))
    (c : Role) (x : Fin b) :=
  total (List.finRange b) (fun y => total (List.finRange b)
    (fun z => indicator (cells E C g c x y z)))

theorem cells_eq (x y z : Fin b) :
    cells E C g c x y z = (stem E C g c x y && cap E C g c x y z) := by
  simp only [cells,stem,cap,leg,boundary,Engine.through,contact,canSee,List.all_cons,
    List.all_nil,Bool.and_true]
  rw [symm_link E (c.prev,z) (c.next,y)]
  grind

theorem mass_all (b : Nat) : mass (List.finRange b) = (b:Rat) := by
  rw [mass,List.length_finRange]

theorem permutation_total {α : Type} {L M : List α} (eq : L.Perm M) (f : α → Rat) :
    total L f = total M f := by
  unfold total
  induction eq with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons];grind
  | trans _ _ ih ig => exact ih.trans ig

theorem chances (bounds : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1)
    (g : Option (Fin j)) (c : Role) : 0 ≤ chance δ g c ∧ chance δ g c ≤ 1 := by
  cases g
  · exact ⟨by change (0:Rat) ≤ 1; decide,Rat.le_refl⟩
  · exact bounds _

theorem leg_count (reg : Regular E (List.finRange b) (List.finRange b) p h)
    (mixed : GuestOrder E C p δ h) (g : Option (Fin j))
    {B : List (Site b)} (ok : Admissible c B) (few : B.length ≤ 7) :
    Small (h*b) (total (List.finRange b) (fun x => indicator (leg E C g c B x)) -
      p^B.length*(chance δ g c*b)) := by
  have q : Near (total (List.finRange b) (fun x => indicator (leg E C g c B x)))
      (p^B.length*(chance δ g c*b)) (h*b) := by
    cases g with
    | none =>
      have sub : B ⊆ sites (List.finRange b) := by intro x _;simp [at_site]
      have a := reg c B ok sub
      simpa only [total,leg,flag,Bool.true_and,sum_events,chance,Rat.one_mul,hits,
        List.length_finRange] using a
    | some i =>
      simpa only [total,leg,flag,sum_events,chance,markedCount] using mixed i c B ok few
  have k := q.up
  have l := q.down
  exact ⟨by grind only,by grind only⟩

theorem stem_count (reg : Regular E (List.finRange b) (List.finRange b) p h)
    (mixed : GuestOrder E C p δ h) (g : Option (Fin j)) (c : Role) (x : Fin b) :
    Small (h*b) (total (List.finRange b) (fun y => indicator (stem E C g c x y)) -
      p*(chance δ g c.next*b)) := by
  have o : Admissible c.next [(c,x)] := by simp [Admissible,c.neq]
  have e := leg_count reg mixed g o (by simp)
  rw [show ([(c,x)] : List (Site b)).length=1 from rfl,
    Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at e
  exact e

theorem unequal (val : Valid E) (hit : stem E C g c x y = true) : x ≠ y := by
  have h : linked E (c.next,y) (c,x) = true := by
    simpa [stem,leg,canSee] using (Bool.and_eq_true _ _ |>.mp hit).2
  rw [symm_link] at h
  exact (val _ ((directed_link val rfl).mp h)).2

theorem cap_count (reg : Regular E (List.finRange b) (List.finRange b) p h)
    (mixed : GuestOrder E C p δ h) (g : Option (Fin j)) (c : Role)
    (ne : x ≠ y) :
    Small (h*b) (total (List.finRange b) (fun z => indicator (cap E C g c x y z)) -
      (p*p)*(chance δ g c.prev*b)) := by
  have o : Admissible c.prev [(c,x),(c.next,y)] := by
    cases c <;> simp [Admissible,Role.next,Role.prev,ne]
  have e := leg_count reg mixed g o (by simp)
  rw [show ([(c,x),(c.next,y)] : List (Site b)).length=2 from rfl,
    Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at e
  exact e

end BHPT.PathCase.Engine.Measure
