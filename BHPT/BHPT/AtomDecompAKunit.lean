module
public import BHPT.AtomDecompAKpeel

@[expose] public section

/-! One flagged vertex. The prescribed multiplier v exactly
cancels its fresh uniform draw; unprescribed draws integrate to
one against every continuation independent of that coordinate. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v : Nat} {p : Rat}

theorem pull_one (A : RevealStep v p) (y : Fin v) (f : Trace v→Rat) (s : Trace v) :
    pull A (some y) f s=A.mass s y*((v:Rat)*f (y::s)) := by
  let g (x : Fin v) := A.mass s x*((v:Rat)*f (x::s))
  have q : ((List.finRange v).filter fun x => decide (x=y)).Perm [y] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun x => by simp only [List.mem_filter,List.mem_finRange,decide_eq_true_eq,
        true_and,List.mem_singleton])
  have e := rat_sum_perm q g
  rw [sum_filter_as_ite,List.map_singleton,List.sum_singleton] at e
  refine Eq.trans ?_ e
  unfold pull
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases h : x=y <;>
    simp [h,g,agrees,indicator,dial,Rat.mul_zero,Rat.zero_mul,Rat.mul_one]

theorem pull_open {m : Flags} {f : Trace v→Rat} (ok : Stable m f)
    (marked : m 0=true) (A : RevealStep v p) (s : Trace v) (y : Fin v) :
    pull A none f s=f (y::s) := by
  have e (x : Fin v) :
      A.mass s x*(dial (v:=v) none*indicator (agrees x none)*f (x::s))=f (y::s)*A.mass s x := by
    rw [ok.skip marked s x y]
    change A.mass s x*((1:Rat)*1*f (y::s))=_
    rw [Rat.one_mul,Rat.one_mul,Rat.mul_comm]
  unfold pull
  simp only [e,rat_sum_map_scale,A.total,Rat.mul_one]

theorem fresh_pull (v0 : 0<v) (A : RevealStep v p) {m : Flags}
    (b : Option (Fin v)) {f : Trace v→Rat} (ok : Stable m f) :
    pull (if m 0 then fresh v0 A else A) b f=pull A (if m 0 then none else b) f := by
  funext s
  by_cases h : m 0=true
  · rw [ite_eq_left h,ite_eq_left h]
    cases b with
    | none =>
      rw [pull_open ok h _ s ⟨0,v0⟩,pull_open ok h _ s ⟨0,v0⟩]
    | some y =>
      rw [pull_one,pull_open ok h _ s y]
      change (v:Rat)⁻¹*((v:Rat)*f (y::s))=_
      rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),
          Rat.one_mul]
  rw [ite_eq_right h,ite_eq_right h]

end BHPT.AtomPrep.Spur
