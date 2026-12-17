module
public import BHPT.AtomDecompACtests

@[expose] public section

/-! A source law may have been repaired off its live support.
What matters for the conditional centering step is the total
variation of the whole profile, including its forbidden atoms. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor
variable {v : Nat} {d C : Rat} {w f : Fin v→Rat}

def ProfileNear (w f : Fin v→Rat) (d : Rat) : Prop :=
  ((List.finRange v).map fun u => (w u-f u).abs).sum ≤ (v:Rat)*d

namespace ProfileNear

theorem same (w : Fin v→Rat) : ProfileNear w w 0 := by
  simp only [ProfileNear,Rat.sub_self,Rat.abs_of_nonneg (show (0:Rat)≤0 from Rat.le_refl),
    rat_sum_const,Rat.mul_zero,Rat.le_refl]

theorem by_coord (e : Fin v→Rat) (diff : ∀ u,Box (w u-f u) (e u))
    (bound : ((List.finRange v).map e).sum≤(v:Rat)*d) :
    ProfileNear w f d := by
  refine Rat.le_trans (rat_sum_map_le _ _ _ ?_) bound
  intro u _
  have b := diff u
  by_cases q : 0≤w u-f u
  · rw [Rat.abs_of_nonneg q]; exact b.2
  rw [Rat.abs_of_nonpos (by grind)]
  have p := b.1
  grind

theorem by_exception (Z : List (Fin v)) {a b : Rat} (b0 : 0≤b)
    (good : ∀ u,u∉Z → Box (w u-f u) a)
    (bad : ∀ u,u∈Z → Box (w u-f u) (a+b))
    (scale : (v:Rat)*a+(Z.length:Rat)*b≤(v:Rat)*d) :
    ProfileNear w f d := by
  let X := (List.finRange v).filter fun u => decide (u∈Z)
  have sub : X⊆Z := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have cap : X.length≤Z.length :=
    List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) sub
  apply by_coord (fun u => a+if decide (u∈Z) then b else 0)
  · intro u
    by_cases m : u∈Z
    · simpa only [m,decide_true,ite_true] using bad u m
    · simpa only [m,decide_false,Bool.false_eq_true,ite_false,Rat.add_zero] using good u m
  rw [rat_sum_map_add,rat_sum_const,List.length_finRange,←sum_filter_as_ite,rat_sum_const]
  exact Rat.le_trans (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap) b0)) scale

theorem expectation (v0 : 0<v) (a : ProfileNear w f d)
    (q : Fin v→Rat) (c0 : 0≤C) (price : ∀ u,Box (q u) C) :
    Box (((List.finRange v).map fun u => w u/(v:Rat)*q u).sum -
          ((List.finRange v).map fun u => f u/(v:Rat)*q u).sum) (d*C) := by
  let l := (v:Rat)⁻¹
  have vp := Rat.natCast_pos.mpr v0
  have l0 : 0≤l := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  have lc : Box l l := ⟨by grind,Rat.le_refl⟩
  rw [←rat_sum_map_sub]
  let weight := fun u => (l*C)*(w u-f u).abs
  have k (u : Fin v) : Box (w u/(v:Rat)*q u-f u/(v:Rat)*q u) (weight u) := by
    rw [show w u/(v:Rat)*q u-f u/(v:Rat)*q u=l*q u*(w u-f u) by
      unfold l; rw [Rat.div_def,Rat.div_def]; grind]
    exact (lc.mul (price u)).mul (Box.abs_self _)
  apply (sum_box _ _ weight (fun u _ => k u)).weaken
  unfold weight
  rw [rat_sum_map_scale]
  have p := Rat.mul_le_mul_of_nonneg_left a (Rat.mul_nonneg l0 c0)
  rw [show l*C*((v:Rat)*d)=l*(v:Rat)*(d*C) by grind] at p
  unfold l at *
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt vp),Rat.one_mul] at p

end ProfileNear
end BHPT.AtomPrep.PinMerge
