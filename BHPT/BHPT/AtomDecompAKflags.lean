module
public import BHPT.AtomDecompAIwriters

@[expose] public section

/-! Independent replacement of selected child steps. The score
identity below uses actual chronological kernels and histories,
not an independent replacement of their final marginal laws. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v : Nat} {p : Rat}

abbrev Flags := Nat→Bool

def later (m : Flags) : Flags := fun i => m (i+1)

def Same (m : Flags) (s t : Trace v) : Prop :=
  s.length=t.length ∧ ∀ i,m i=false→s[i]?=t[i]?

def Stable (m : Flags) (f : Trace v→Rat) : Prop :=
  ∀ s t,Same m s t→f s=f t

def Safe : Flags→List (RevealStep v p)→Prop
  | _,[] => True
  | m,A::R => (∀ y,Stable (later m) (fun s => A.mass s y)) ∧ Safe (later m) R

theorem push_same {m : Flags} {s t : Trace v} (e : Same (later m) s t) (x : Fin v) :
    Same m (x::s) (x::t) := by
  refine ⟨congrArg Nat.succ e.1,?_⟩
  intro i h
  cases i with
  | zero => rfl
  | succ i => exact e.2 i h

theorem Stable.skip {m : Flags} {f : Trace v→Rat} (h : Stable m f)
    (flag : m 0=true) (s : Trace v) (x y : Fin v) :
    f (x::s)=f (y::s) := by
  apply h
  refine ⟨rfl,?_⟩
  intro i a
  cases i with
  | zero => exact False.elim (Bool.noConfusion (flag.symm.trans a))
  | succ i => rfl

theorem uniform_limit (A : RevealStep v p) (v0 : 0<v) : (v:Rat)⁻¹≤p := by
  have u := rat_sum_map_le (List.finRange v) (A.mass []) (fun _ => p)
    (fun x _ => A.cap [] x)
  rw [A.total,rat_sum_const,List.length_finRange] at u
  have v1 := Rat.natCast_pos.mpr v0
  apply Rat.le_of_mul_le_mul_right _ v1
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt v1),Rat.mul_comm p]

def fresh (v0 : 0<v) (A : RevealStep v p) : RevealStep v p where
  mass _ _ := (v:Rat)⁻¹
  nonneg _ _ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  total _ := by
    rw [rat_sum_const,List.length_finRange,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]
  cap _ _ := uniform_limit A v0

def changeSteps (v0 : 0<v) : Flags→List (RevealStep v p)→List (RevealStep v p)
  | _,[] => []
  | m,A::R => (if m 0 then fresh v0 A else A) :: changeSteps v0 (later m) R

def erase : Flags→BulkPattern v→BulkPattern v
  | _,[] => []
  | m,b::H => (if m 0 then none else b) :: erase (later m) H

theorem change_size (v0 : 0<v) (m : Flags) (R : List (RevealStep v p)) :
    (changeSteps v0 m R).length=R.length := by
  induction R generalizing m with
  | nil => rfl
  | cons A R ih => exact congrArg Nat.succ (ih (later m))

theorem erase_size (m : Flags) (H : BulkPattern v) : (erase m H).length=H.length := by
  induction H generalizing m with
  | nil => rfl
  | cons b H ih => exact congrArg Nat.succ (ih (later m))

theorem change_none (v0 : 0<v) (R : List (RevealStep v p)) :
    changeSteps v0 (fun _ => false) R=R := by
  induction R with
  | nil => rfl
  | cons A R ih => exact congrArg (A::·) ih

end BHPT.AtomPrep.Spur
