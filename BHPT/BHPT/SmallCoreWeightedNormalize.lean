module
public import BHPT.SmallCoreWeightedTiny

@[expose] public section

/-! Valid proportional slot selection, with a measurable exact
denominator and no additional probability source. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs

theorem positive_total {A : List (Fin w)} (room : 0<A.length)
    (f : {x : Fin w // x∈A}→Rat) (positive : ∀ x,0<f x) :
    0<rowMass A.attach f := by
  obtain ⟨x,yes⟩ := List.length_pos_iff_exists_mem.mp room
  let a : {x : Fin w // x∈A} := ⟨x,yes⟩
  have low := DiffuseOwner.test_not_too_large A.attach f
    (fun y _ => Rat.le_of_lt (positive y)) a (List.mem_attach _ a)
  have hi := positive a
  grind

def Law.normalize {A : List (Fin w)} (room : 0<A.length)
    (f : {x : Fin w // x∈A}→Rat) (positive : ∀ x,0<f x) : Law A where
  mass := fun x => f x/(rowMass A.attach f)
  positive x := Rat.mul_pos (positive x) (Rat.inv_pos.mpr (positive_total room f positive))
  total := by
    let F := rowMass A.attach f
    have e (x : {x : Fin w // x∈A}) : f x/(rowMass A.attach f)=F⁻¹*f x := by
      rw [Rat.div_def,Rat.mul_comm]
    rw [rowMass_congr _ _ _ (fun x _ => e x),rowMass_scale]
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (positive_total room f positive))

theorem Law.normalized_average {A : List (Fin w)} (room : 0<A.length)
    (f : {x : Fin w // x∈A}→Rat) (positive : ∀ x,0<f x)
    (g : {x : Fin w // x∈A}→Rat) :
    (Law.normalize room f positive).average g=
      (rowMass A.attach (fun x => f x*g x))/(rowMass A.attach f) := by
  unfold Law.average
  rw [Rat.div_def]
  let d := (rowMass A.attach f)⁻¹
  have h (x : {x : Fin w // x∈A}) :
      (Law.normalize room f positive).mass x*g x=d*(f x*g x) := by
    change (f x*d)*g x=d*(f x*g x)
    grind
  rw [rowMass_congr _ _ _ (fun x _ => h x),rowMass_scale]
  exact Rat.mul_comm _ _

/-- Actual entry mean for the weighted load of one named host. -/
theorem Law.named_hit_mean {A : List (Fin w)} (nd : A.Nodup) (room : 0<A.length)
    (f : Fin w→Rat) (positive : ∀ x∈A,0<f x)
    (v : Rat) (target : Fin w) :
    (Law.normalize room (fun x => f x.val) (fun x => positive _ x.property)).average
      (fun x => if x.val=target then v else 0)=
      if target∈A then v*f target/(rowMass A f) else 0 := by
  rw [Law.normalized_average]
  have e : rowMass A.attach (fun x => f x.val)=rowMass A f := by
    change rowMass A.attach (fun x => f ((Subtype.val) x))=_
    rw [←rowMass_map,List.attach_map_subtype_val]
  have m : rowMass A.attach (fun x => f x.val*(if x.val=target then v else 0))=
      rowMass A (fun x => if target=x then v*f target else 0) := by
    calc
      _=rowMass A.attach (fun a => if target=a.val then v*f target else 0) := by
        apply rowMass_congr
        intro a _
        by_cases h : a.val=target
        · simp [h,Rat.mul_comm]
        · have ne : target≠a.val := fun e => h e.symm
          simp [h,ne]
      _=rowMass (A.attach.map Subtype.val) (fun a => if target=a then v*f target else 0) :=
        (rowMass_map A.attach (fun a : {x : Fin w // x∈A} => a.val)
          (fun a : Fin w => if target=a then v*f target else 0)).symm
      _=_ := by rw [List.attach_map_subtype_val]
  rw [e,m,rowMass_point A nd]
  by_cases yes : target∈A <;> simp [yes,Rat.div_def,Rat.zero_mul]

end BHPT.SmallCore.BlockEligibility.Weighted
