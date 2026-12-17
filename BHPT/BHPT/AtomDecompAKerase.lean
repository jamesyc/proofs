module
public import BHPT.AtomDecompAKunit

@[expose] public section

/-! Erasure on arbitrary cylinder tests, including those with
several marks or repeated host names. Only the chronological
noninterference condition is required. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v : Nat} {p : Rat} {m : Flags} {R : List (RevealStep v p)}

theorem erased_charge (v0 : 0<v) (safe : Safe m R)
    {H : BulkPattern v} (length : H.length=R.length) {f : Trace v→Rat}
    (ok : Stable m f) :
    charge (changeSteps v0 m R) H f=charge R (erase m H) f := by
  induction R generalizing m H f with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero length
    rfl
  | cons A R ih =>
    cases H with
    | nil => cases length
    | cons b H =>
      rw [Safe] at safe
      rw [changeSteps,erase,peel,peel,fresh_pull v0 A b ok]
      exact ih safe.2 (Nat.succ.inj length) (ok.pull_up safe.1 _)

theorem erased_price (v0 : 0<v) (safe : Safe m R)
    {H : BulkPattern v} (length : H.length=R.length) :
    (v:Rat)^(pins H).length*price (changeSteps v0 m R) H =
      (v:Rat)^(pins (erase m H)).length*price R (erase m H) := by
  rw [←cost,←cost]
  exact erased_charge v0 safe length (fun _ _ _ => rfl)

theorem free_price (R : List (RevealStep v p)) :
    price R (List.replicate R.length none)=1 := by
  have all (s : Trace v) : fits (List.replicate s.length none) s=true := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.length_cons,List.replicate_succ]
      change (fits (List.replicate s.length none) s && true)=true
      exact Bool.and_eq_true_iff.mpr ⟨ih,rfl⟩
  rw [←BulkPrior.histories_one R,total_trace_is_mean]
  rw [price,←BulkPrior.point_mean]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s m
  have eq : s.length=R.length := label_tuple_length m
  rw [←eq,all]
  rfl

end BHPT.AtomPrep.Spur
