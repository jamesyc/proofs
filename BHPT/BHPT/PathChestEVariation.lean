module
public import BHPT.PathChestEPredicted

@[expose] public section

/-! D→E one-factor comparison in units of host indices. The cost
is z for the D singleton measurement, plus one for the b−1
denominator on a diagonal. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

variable {L : SideLayout b} {j : Nat}
  {A : List (Fin j×Fin b)} {V : Fin j→List (Fin (hostOrder b))}
  {side : Bool→Rat} {cross : Rat} {δ : Role→Rat} {z : Rat}
  (live : Live L G) (sl : ∀ i,E.side (L.left.toFun i)=false)
  (sr : ∀ i,E.side (L.right.toFun i)=true)
  (tr : tracks L G A V (StageG.rate side cross δ) z)
variable {Δ : Rat} (M : MenuPlan E.roster.templates 8 17 Δ)
  (legal : ∀ a∈M.T,E.roster.positionLegal a)

include live sl sr tr M legal in
theorem paid_rate (a k : Bool) (z0 : 0≤z) (hb : 0<b) :
    Near ((bankFraction E (degreeKey a k)*(if k then side a else cross))*(b:Rat))
      (retainedMean E a k) z := by
  let f := bankFraction E (degreeKey a k)
  obtain ⟨f0,f1⟩ := bankFraction_range E M legal (degreeKey a k)
  have p := (tracked_mean E live sl sr tr a k z0 hb).scale f0
  have h := Rat.mul_le_mul_of_nonneg_right f1 z0
  rw [Rat.one_mul] at h
  have r := p.grow h
  have eq : f*(degreeMultiplier k*((bankEdges E (degreeKey a k)).length:Rat)*(b:Rat)⁻¹)=
      retainedMean E a k := by
    unfold f retainedMean
    rw [←Rat.mul_assoc,←Rat.mul_assoc,Rat.mul_comm _ (degreeMultiplier k),
      Rat.mul_assoc _ _ ((bankEdges E (degreeKey a k)).length:Rat),exact_fraction E M legal]
  rw [Rat.mul_assoc]
  unfold f at eq
  rw [eq] at r
  exact r

include live sl sr tr M legal in
theorem menu_variation (z0 : 0≤z) (hb : 1<b)
    (du : ∀ a,0≤δ a ∧ δ a≤1) (su : ∀ a,0≤side a ∧ side a≤1) (cu : 0≤cross ∧ cross≤1) :
    Variation (fun x : Literal b j => bankRetention E x * StageG.rate side cross δ x)
      (plannedPrice E δ) (z+1) := by
  have one : (0:Rat)≤1 := by decide
  refine ⟨?_,planned_unit E live sl sr M legal hb du,?_⟩
  · intro x
    have d : 0≤StageG.rate side cross δ x ∧ StageG.rate side cross δ x≤1 := by
      cases x with
      | side p => exact su p.plus
      | cross _ _ => exact cu
      | mask _ k => cases k; exact du .x;exact du .y
      | task _ => exact du .z
    have a := keep_unit E M legal x
    have h := Rat.mul_le_mul_of_nonneg_right a.2 d.1
    rw [Rat.one_mul] at h
    exact ⟨Rat.mul_nonneg a.1 d.1,Rat.le_trans h d.2⟩
  · have proj (a : Bool) := planned_degree_bands (E:=E)
      (side:=fun s => ratio (2*owed E s) (b*(b-1)))
      (cross:=ratio (transverse E) (b*b)) hb a (fun _ => 1)
      (Rat.one_mul _) (Rat.one_mul _) ((owed_caps E live sl sr M legal).1 a)
    intro x
    cases x with
    | side p =>
      have h := (proj p.plus).1
      rw [Rat.one_mul] at h
      exact (paid_rate E live sl sr tr M legal p.plus true z0 (by omega)).combine h.symm
    | cross _ _ =>
      have h := (proj false).2
      rw [Rat.one_mul] at h
      have r := paid_rate E live sl sr tr M legal false false z0 (by omega)
      simp only [retainedMean,degreeKey,degreeMultiplier,Bool.false_eq_true,ite_false,bankOwed,Rat.one_mul] at r
      exact (r.combine h.symm).grow (by grind only)
    | mask _ k =>
      cases k <;> simp only [bankRetention,plannedPrice,StageG.rate,Rat.one_mul] <;>
        exact (Near.refl _).grow (by grind only)
    | task _ =>
      simp only [bankRetention,plannedPrice,StageG.rate,Rat.one_mul]
      exact (Near.refl _).grow (by grind only)

end BHPT.PathCase.StageG
