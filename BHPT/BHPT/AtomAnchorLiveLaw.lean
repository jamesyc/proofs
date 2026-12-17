module
public import BHPT.AtomAnchorGuards

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

private theorem prod_zero_at (L : List α) (f : α→Rat) (x : α) (hx : x∈L) (zero : f x=0) :
    (L.map f).prod=0 := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hx with (rfl|h)
    · rw [zero,Rat.zero_mul]
    · rw [ih h,Rat.mul_zero]

theorem AnchorTags.raw_zero_slot (T : AnchorTags v g) (i : Fin g) (D : List (Fin v))
    (y : Fin v) (h : T.slot i y=0) : T.raw i D y=0 := by
  rw [AnchorTags.raw,h,Rat.mul_zero,Rat.zero_mul]

theorem AnchorTags.raw_zero_edge (T : AnchorTags v g) (i : Fin g) (D : List (Fin v))
    {x y : Fin v} (m : x∈D) (h : T.direct x y=0) : T.raw i D y=0 := by
  rw [AnchorTags.raw,prod_zero_at D (fun x => T.direct x y) x m h,Rat.mul_zero]

def AnchorGuardStock.law (S : AnchorGuardStock v g) (T : AnchorTags v g) (i : Fin g)
    (near earlier direct : List (Fin v)) : Fin v→Rat :=
  anchorMeasure (T.raw i direct) (S.allowed i near earlier direct)

theorem AnchorGuardStock.law_support {S : AnchorGuardStock v g} {T : AnchorTags v g} {i : Fin g}
    {near earlier direct : List (Fin v)} {y : Fin v} (pos : 0<S.law T i near earlier direct y) :
    S.allowed i near earlier direct y=true ∧ T.raw i direct y≠0 := by
  have n : anchorNum (T.raw i direct) (S.allowed i near earlier direct) y≠0 := by
    intro eq
    have z : S.law T i near earlier direct y=0 := by
      unfold AnchorGuardStock.law anchorMeasure
      rw [eq,Rat.zero_mul]
    exact (Rat.ne_of_gt pos) z
  cases s : S.allowed i near earlier direct y
  · exact False.elim (n (by simp [anchorNum,s]))
  · exact ⟨rfl,by simpa only [anchorNum,s,ite_true] using n⟩

/-- Exact guarded distribution (A), with old physical and slot
debts discharged on the positive-support event, *without*
counting all those large stocks in the denominator loss. -/
theorem AnchorGuardStock.actual_law (S : AnchorGuardStock v g) (T : AnchorTags v g) (i : Fin g)
    (near earlier direct : List (Fin v)) (C ε : Rat) (bounds : T.Bounded C) (v0 : 0<v)
    (sz : direct.length≤2) (full : Box (anchorSum (T.raw i direct)-(v:Rat)) (ε*(v:Rat)))
    (fit : ε*(v:Rat)+((S.targets i near earlier direct).length:Rat)*C^4≤(v:Rat)/2)
    (oldSlots : List (Fin v)) (oldEdges : List (Edge v))
    (oldSlotZero : ∀ y∈oldSlots,T.slot i y=0)
    (oldDirectZero : ∀ x∈direct,∀ y,∀ (d : x≠y),Edge.ofDistinct x y d∈oldEdges→T.direct x y=0)
    (parent : direct ⊆ near) :
    anchorSum (S.law T i near earlier direct)=1 ∧
    (∀ y,0≤S.law T i near earlier direct y ∧ S.law T i near earlier direct y≤2*C^4/(v:Rat)) ∧
    (∀ y,0<S.law T i near earlier direct y→
      S.allowed i near earlier direct y=true ∧ y∉oldSlots ∧ y∉S.newSlots i ∧
      ∀ x∈direct,∃ d : x≠y,Edge.ofDistinct x y d∉oldEdges++S.liveDirect) ∧
    (∃ y,0<S.law T i near earlier direct y) := by
  let allowed := S.allowed i near earlier direct
  let raw := T.raw i direct
  let f := S.law T i near earlier direct
  have width := T.raw_interval bounds i direct sz
  have C0 : 0≤C := by have t := bounds.one; grind
  have C4 := Rat.pow_nonneg (n := 4) C0
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (S.rejected i near earlier direct)) C4
  have loss := Rat.le_trans (rat_add_le Rat.le_refl a) fit
  have den := anchor_denom_certified raw allowed (C^4) ε width full loss
  have half0 : 0<(v:Rat)/2 := Rat.mul_pos (Rat.natCast_pos.mpr v0) (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have den0 : 0<anchorSum (anchorNum raw allowed) := by grind
  have one : anchorSum f=1 := anchor_measure_norm raw allowed den0
  refine ⟨one,anchor_measure_bounds raw allowed v0 (C^4) C4 width den,?_,?_⟩
  · intro y p
    obtain ⟨mask,nonzero⟩ := AnchorGuardStock.law_support p
    have good := AnchorGuardStock.rules mask
    refine ⟨mask,fun m => nonzero (AnchorTags.raw_zero_slot T i direct y (oldSlotZero y m)),good.1,?_⟩
    intro x hx
    have neq : x≠y := by
      intro eq
      subst x
      exact good.2.2.1 y (parent hx) (radius_self _ _ _)
    refine ⟨neq,?_⟩
    intro m
    rcases List.mem_append.mp m with old|new
    · exact nonzero (AnchorTags.raw_zero_edge T i direct hx (oldDirectZero x hx y neq old))
    · exact good.2.2.2.2.1 x hx (old_neighbors_cover _ _ _ neq new)
  · by_cases ex : ∃ y,0<f y
    · exact ex
    · have m := rat_sum_map_le (List.finRange v) f (fun _ => 0)
        (fun y _ => Rat.not_lt.mp (fun yp => ex ⟨y,yp⟩))
      rw [rat_sum_const,Rat.mul_zero] at m
      change anchorSum f≤0 at m
      rw [one] at m
      exact False.elim ((by decide : ¬(1:Rat)≤0) m)

end BHPT.AtomPrep.PinMerge
