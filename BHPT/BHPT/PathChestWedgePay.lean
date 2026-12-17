module
public import BHPT.PathChestWedgeSpent

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

def quote (B : Book b) (O : List (Fin b)) (C : Chest b j)
    (g : Option (Fin j)) (c : Role) (x y z : Fin b) :=
  B.pay (rotate c x y z) *
    indicator (decide (y ∈ O ∧ z ∈ O) && (flag C g c.next y && flag C g c.prev z))

theorem quote_price (s : Split v) (d : Fractional v u l IO OI U W) (e : Exposure v a l)
    (part : (v.I++v.O).Perm (List.finRange b))
    (C : Chest b j) (g : Option (Fin j)) (c : Role) (x y z : Fin b) :
    Small 13 (a*(v.p*v.p*b*quote (Round.sheet s d) v.O C g c x y z -
      indicator (reduced v.E v.O C g c x y z))) := by
  by_cases h : y ∈ v.O ∧ z ∈ v.O ∧ flag C g c.next y ∧ flag C g c.prev z
  · obtain ⟨hy,hz,hf,hk⟩ := h
    obtain ⟨r,q⟩ := outer_price s d (part.mem_iff.mpr (by simp : x ∈ List.finRange b)) hy hz c
    have tag : quote (Round.sheet s d) v.O C g c x y z =
        (Round.sheet s d).pay (rotate c x y z) := by
      simp [quote,hf,hk,hy,hz,indicator]
    have eq : reduced v.E v.O C g c x y z = boundary v.E c x y z := by
      simp [reduced,cells,hy,hz,hf,hk]
    rw [tag,eq]
    exact e.local_cost q
  have bad : (decide (y ∈ v.O ∧ z ∈ v.O) &&
      (flag C g c.next y && flag C g c.prev z)) = false := by
    apply Bool.eq_false_iff.mpr
    simpa [and_assoc] using h
  have no : reduced v.E v.O C g c x y z = false := by
    apply Bool.eq_false_iff.mpr
    simp only [reduced,cells]
    grind
  rw [quote,bad,no,show indicator false = 0 by rfl,Rat.mul_zero,Rat.mul_zero,sub_nil,Rat.mul_zero]
  exact Small.zero (by decide)

theorem scaled_book (s : Split v) (d : Fractional v u l IO OI U W)
    (part : (v.I++v.O).Perm (List.finRange b))
    (C : Chest b j) (g : Option (Fin j)) (c : Role) (x : Fin b) :
    referenceCells C v.O g c x (Round.sheet s d) =
      total (List.finRange b) (fun y => total (List.finRange b)
        (quote (Round.sheet s d) v.O C g c x y)) := by
  apply total_eq
  intro y _
  exact permutation_total part _

theorem booking_error (s : Split v) (d : Fractional v u l IO OI U W)
    (e : Exposure v a l) (part : (v.I++v.O).Perm (List.finRange b))
    (C : Chest b j) (g : Option (Fin j)) (c : Role) (x : Fin b) :
    Small (13*b*b) (a*(v.p*v.p*b*predicted (Round.sheet s d) (ray C v.O g c x) -
      reducedCount v.E v.O C g c x)) := by
  rw [predict_visible,scaled_book _ _ part]
  have q := total_small (L:=List.finRange b) fun y _ =>
    total_small (L:=List.finRange b) fun z _ => quote_price s d e part C g c x y z
  simp only [mass_all,mul_total,sub_total] at q
  rw [show (b:Rat)*(b*13) = 13*b*b by grind only] at q
  exact q


end BHPT.PathCase.Engine.Measure
