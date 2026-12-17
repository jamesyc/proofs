module
public import BHPT.AtomDecompAKflags

@[expose] public section

/-! Recursion for a normalized cylinder observable against an
arbitrary (possibly signed) continuation. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v : Nat} {p : Rat}

def dial : Option (Fin v)→Rat
  | none => 1
  | some _ => (v:Rat)

def coef (H : BulkPattern v) (s : Trace v) :=
  (v:Rat)^(pins H).length * indicator (fits H s)

theorem coef_step (b : Option (Fin v)) (H : BulkPattern v) (x : Fin v) (s : Trace v) :
    coef (b::H) (x::s)=coef H s*(dial b*indicator (agrees x b)) := by
  have value : indicator (fits (b::H) (x::s))=
      indicator (fits H s)*indicator (agrees x b) := by
    change indicator (fits H s && agrees x b)=_
    cases fits H s <;> cases agrees x b <;>
      simp [indicator,Rat.mul_zero]
  unfold coef
  rw [value]
  cases b with
  | none =>
    simp only [pins,List.filterMap_cons,id_eq,dial,Rat.one_mul,Rat.mul_assoc]
  | some z =>
    simp only [pins,List.filterMap_cons,id_eq,dial,List.length_cons,Rat.pow_succ]
    grind

def charge (R : List (RevealStep v p)) (H : BulkPattern v) (f : Trace v→Rat) :=
  traceMean (BulkPrior.histories R) fun s => coef H s*f s

def pull (A : RevealStep v p) (b : Option (Fin v)) (f : Trace v→Rat) (s : Trace v) :=
  ((List.finRange v).map fun x =>
    A.mass s x * (dial b*indicator (agrees x b)*f (x::s))).sum

theorem peel (A : RevealStep v p) (R : List (RevealStep v p))
    (b : Option (Fin v)) (H : BulkPattern v) (f : Trace v→Rat) :
    charge (A::R) (b::H) f=charge R H (pull A b f) := by
  unfold charge
  rw [BulkPrior.histories_cons,trace_bind,traceMean]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  apply congrArg (s.2*·)
  unfold pull
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [coef_step]
  grind

theorem cost (R : List (RevealStep v p)) (H : BulkPattern v) :
    charge R H (fun _ => 1)=(v:Rat)^(pins H).length * price R H := by
  rw [charge,←BulkPrior.point_mean,price,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  dsimp only [coef]
  grind

theorem Stable.pull_up {m : Flags} {f : Trace v→Rat} (h : Stable m f)
    {A : RevealStep v p} (safe : ∀ y,Stable (later m) (fun s => A.mass s y))
    (b : Option (Fin v)) : Stable (later m) (pull A b f) := by
  intro s t e
  unfold pull
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [show A.mass s x=A.mass t x from safe x s t e,h _ _ (push_same e x)]

end BHPT.AtomPrep.Spur
