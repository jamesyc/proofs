module
public import BHPT.PathChestBoard

@[expose] public section

/-! Integer second-moment mixing for an arbitrary family of row
neighbourhoods. The energy is computed against all columns; the
mixing conclusion allows a restricted column list. -/
namespace BHPT.PathCase.Rect
open SmallCore
variable {α β : Type}

def val (M : α → β → Bool) (x : α) (g : β) := if M x g then 1 else 0

def overlap (M : α → β → Bool) (U : List β) (x y : α) : Nat :=
  U.countP (fun g => M x g && M y g)

def loads (M : α → β → Bool) (X : List α) (g : β) :=
  X.countP (fun x => M x g)

theorem load_mass (M : α → β → Bool) (X : List α) (g : β) :
    loads M X g = mass X (fun x => val M x g) := as_mass _ _

theorem share_mass (M : α → β → Bool) (U : List β) (x y : α) :
    overlap M U x y = mass U (fun g => val M x g * val M y g) := by
  rw [overlap,as_mass]
  apply congrArg (mass U)
  funext g
  by_cases a : M x g <;> by_cases b : M y g <;> simp [val,a,b]

theorem energy (M : α → β → Bool) (X : List α) (U : List β) :
    mass U (fun g => loads M X g * loads M X g) =
      mass X (fun x => mass X (overlap M U x)) := by
  have inner (g : β) : loads M X g * loads M X g =
      mass X (fun x => mass X (fun y => val M x g * val M y g)) := by
    simp only [load_mass,mass_scale]
    change _ = mass X (fun x => val M x g * mass X (fun y => val M y g))
    rw [show (fun x => val M x g * mass X (fun y => val M y g)) =
        (fun x => mass X (fun y => val M y g) * val M x g) from funext (fun _ => Nat.mul_comm ..)]
    rw [mass_scale]
  rw [funext inner,Monitor.interchange U X
    (fun g x => mass X (fun y => val M x g * val M y g))]
  apply congrArg (mass X)
  funext x
  rw [Monitor.interchange U X (fun g y => val M x g * val M y g)]
  exact congrArg (mass X) (funext fun y => (share_mass M U x y).symm)

theorem columns (M : α → β → Bool) (X : List α) (U : List β) :
    (links M X U).length = mass U (loads M X) := by
  rw [transpose, length]
  rfl

theorem load_lower (M : α → β → Bool) (X : List α) (U : List β)
    (l : Nat) (good : ∀ x ∈ X, l ≤ U.countP (M x)) :
    l * X.length ≤ mass U (loads M X) := by
  rw [←columns,length,←mass_const]
  exact DegreeLedger.sum_map_le _ _ _ good

theorem energy_upper (M : α → β → Bool) (X : List α) (U : List β)
    (c : Nat)
    (good : ∀ x ∈ X, mass X (overlap M U x) ≤ c*X.length+3*U.length) :
    mass U (fun g => loads M X g * loads M X g) ≤
      (c*X.length+3*U.length)*X.length := by
  rw [energy,←mass_const]
  exact DegreeLedger.sum_map_le _ _ _ good

theorem two_sum_sq (a b : Nat) : 2*a*b ≤ a*a + b*b := by
  by_cases h : b ≤ a
  · have p := Nat.mul_le_mul_right (a-b) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at p
    have r := Nat.mul_le_mul_left b h
    have s := Nat.mul_le_mul_left a h
    rw [Nat.mul_comm b a] at r
    rw [Nat.mul_assoc]
    omega
  · have p := Nat.mul_le_mul_right (b-a) (Nat.le_of_not_ge h)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at p
    have r := Nat.mul_le_mul_left b (Nat.le_of_not_ge h)
    have s := Nat.mul_le_mul_left a (Nat.le_of_not_ge h)
    rw [Nat.mul_comm b a] at r
    rw [Nat.mul_assoc]
    omega

theorem tangent (a b : Nat) (t : Bool) :
    200*a*b + 19*b*b*(if t then 1 else 0) ≤
      100*(a*a)+100*(b*b)+20*b*(if t then a else 0) := by
  cases t
  · have f := Nat.mul_le_mul_left 100 (two_sum_sq a b)
    simp only [Bool.false_eq_true,ite_false]
    grind
  · have f := two_sum_sq (10*a) (9*b)
    simp only [ite_true]
    grind

theorem perm_mass {X Y : List α} (p : X.Perm Y) (f : α → Nat) :
    mass X f = mass Y f := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (f a + ·) ih
  | swap a b l => simp only [mass,List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem sum_inside [DecidableEq β] {U Y : List β}
    (un : U.Nodup) (yn : Y.Nodup) (sub : Y ⊆ U) (f : β → Nat) :
    mass U (fun g => if g ∈ Y then f g else 0) = mass Y f := by
  have perm : (U.filter fun g => decide (g ∈ Y)).Perm Y :=
    (List.perm_ext_iff_of_nodup (un.filter _) yn).mpr fun g => by
      simp
      exact fun h => sub h
  refine Eq.trans ?_ (perm_mass perm f)
  clear perm sub un
  induction U with
  | nil => simp [mass]
  | cons a U ih =>
    by_cases q : a ∈ Y <;> simp [mass,q] at ih ⊢ <;> exact ih

theorem square_sum [DecidableEq β] {U Y : List β}
    (un : U.Nodup) (yn : Y.Nodup) (sub : Y ⊆ U) (f : β → Nat) (Q b : Nat) :
    200*b*Q*mass U f + 19*b*b*Y.length ≤
      100*(Q*Q)*mass U (fun g => f g*f g) + 100*(b*b)*U.length +
        20*b*Q*mass Y f := by
  have h : mass U (fun g => 200*b*Q*f g + 19*b*b*(if g ∈ Y then 1 else 0)) ≤
      mass U (fun g => 100*(Q*Q)*(f g*f g)+100*(b*b)+20*b*Q*(if g ∈ Y then f g else 0)) := by
    apply DegreeLedger.sum_map_le
    intro g _
    have a := tangent (Q*f g) b (decide (g ∈ Y))
    by_cases ng : g ∈ Y <;> simp only [ng,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false] at a ⊢ <;> grind
  rw [mass_add,mass_scale,mass_scale,sum_inside un yn sub (fun _ => 1),
      mass_const,Nat.one_mul] at h
  rw [mass_add,mass_add,mass_scale,mass_const,mass_scale,sum_inside un yn sub] at h
  exact h

end BHPT.PathCase.Rect
