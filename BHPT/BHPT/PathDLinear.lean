module
public import BHPT.PathDForecastPack

@[expose] public section

/-! The same three-dimensional linear map controls both projections.
A new task requires both old sites, while an old free site is lost
only when that same pair is selected. The subtraction is signed. -/
namespace BHPT.PathCase.StageG.DLaw
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {s b : Nat}

def thin (p : Rat) (u : Role→Rat) : Role→Rat
  | .x => u .x-p*u .z
  | .y => u .y-p*u .z
  | .z => p*u .z

theorem thin_scale (p : Rat) (u : Role→Rat) (t : Rat) (c : Role) :
    thin p (fun k => u k*t) c = thin p u c*t := by
  cases c <;> simp only [thin] <;> grind only

theorem thin_sum {α : Type} (A : List α) (p : Rat) (f : α→Role→Rat) (c : Role) :
    (A.map fun i => thin p (f i) c).sum = thin p (fun r => (A.map fun i => f i r).sum) c := by
  cases c <;> simp only [thin,rat_sum_map_sub,rat_sum_map_scale]

theorem thin_near {p ξ : Rat} (p0 : 0≤p) (p1 : p≤1) (e0 : 0≤ξ)
    {u v : Role→Rat} (a : ∀ c,Near (u c) (v c) ξ) (c : Role) :
    Near (thin p u c) (thin p v c) (ξ+ξ) := by
  have z := (a .z).scale p0
  have cap := Rat.mul_le_mul_of_nonneg_right p1 e0
  rw [Rat.one_mul] at cap
  obtain ⟨y,t⟩ := z
  obtain ⟨x,h⟩ := a c
  cases c <;> simp only [thin] <;> exact ⟨by grind only,by grind only⟩

def incoming (F : Rat) : Role→Rat
  | .x | .y => F
  | .z => F*F

def bit (l r : Bool) : Role→Bool
  | .x => l
  | .y => r
  | .z => l && r

def values (l r : Bool) (c : Role) := indicator (bit l r c)

theorem thin_bit (p : Rat) (l r : Bool) (c : Role) :
    thin p (values l r) c =
    indicator (match c with | .x => l | .y => r | .z => true) *
    prescribedWeight (if l && r then p else 0) (some (Arm.demand c)) := by
  cases c <;> cases l <;> cases r <;> simp [thin,values,indicator,bit,
    prescribedWeight,Arm.demand] <;> grind only

theorem thin_combine {p ξ : Rat} (p0 : 0≤p) (p1 : p≤1) (e0 : 0≤ξ)
    {α : Type} (L : List α) (f : α→Role→Rat) (u : Role→Rat) (m : Rat)
    (h : ∀ c, Near (L.map (fun i => f i c)).sum (u c*m) ξ) (c : Role) :
    Near (L.map (fun i => thin p (f i) c)).sum (thin p u c*m) (ξ+ξ) := by
  rw [thin_sum,←thin_scale]
  exact thin_near p0 p1 e0 h c

end BHPT.PathCase.StageG.DLaw
