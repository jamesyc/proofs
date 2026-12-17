module
public import BHPT.PathChestPhysicalRoute

@[expose] public section

/-! Preparing common, balanced crossing margins. All degree
requirements are expressed in the actual oriented host. -/

namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M X : List (Fin b)} {p d : Rat}

def Role.prev (c : Role) := c.next.next
theorem Role.prev_next (c : Role) : c.prev.next = c := c.thrice
theorem Role.next_prev (c : Role) : c.next.prev = c := c.thrice

abbrev Matrix (b : Nat) := Fin b → Fin b → Rat
def sideValue (E : ArcStock b) (c : Role) (x y : Fin b) :=
  Coins.indicator (contact E c c.next x y)

def degreeOut (E : ArcStock b) (X : List (Fin b)) (c : Role) (x : Fin b) :=
  total X (sideValue E c x)

def degreeIn (E : ArcStock b) (X : List (Fin b)) (c : Role) (x : Fin b) :=
  total X (fun y => sideValue E c.prev y x)

def weight (E : ArcStock b) (X : List (Fin b)) (c : Role) :=
  total X (degreeOut E X c)

theorem weight_in (E : ArcStock b) (X : List (Fin b)) (c : Role) :
    total X (degreeIn E X c) = weight E X c.prev := by
  unfold weight degreeOut degreeIn
  exact (swap_total X X (sideValue E c.prev)).symm

theorem regular_degree (q : Regular E M X p d) (x : Fin b) (hx : x ∈ M)
    (c f : Role) (df : c ≠ f) :
    Small (d*mass X)
      (total X (fun y => Coins.indicator (contact E c f x y)) - p*mass X) := by
  have a : Admissible f [(c,x)] := by simp [Admissible,Ne.symm df]
  have z := q f [(c,x)] a
    (by intro y hy;rw [List.mem_singleton.mp hy];exact at_site.mpr hx)
  have eq : canSee E f [(c,x)] = (fun y => contact E c f x y) := by
    funext y
    simp only [canSee,List.all_cons,List.all_nil,Bool.and_true,contact]
    exact symm_link E _ _
  have eq' : p^([(c,x)] : List (Site b)).length = p := by
    change p^(0+1) = p;rw [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  rw [hits,eq,eq'] at z
  unfold total mass
  rw [sum_events]; rcases z with ⟨l,h⟩
  constructor <;> grind

theorem regular_out (q : Regular E M X p d) {x : Fin b} (hx : x ∈ M) (c : Role) :
    Small (d*mass X) (degreeOut E X c x - p*mass X) :=
  regular_degree q x hx c c.next (Ne.symm c.neq)

theorem regular_in (q : Regular E M X p d) {x : Fin b} (hx : x ∈ M) (c : Role) :
    Small (d*mass X) (degreeIn E X c x - p*mass X) := by
  have z := regular_degree q x hx c c.prev (Ne.symm c.no_reverse)
  have eq : (fun y => Coins.indicator (contact E c c.prev x y)) =
      (fun y => sideValue E c.prev y x) := by
    funext y
    rw [sideValue,c.prev_next]
    exact congrArg Coins.indicator (symm_link E _ _)
  rw [eq] at z;exact z

theorem regular_weight (q : Regular E M X p d) (sub : X ⊆ M) (c : Role) :
    Small (mass X*(d*mass X)) (weight E X c - mass X*(p*mass X)) := by
  have r := total_small (L:=X) (f:=fun x => degreeOut E X c x - p*mass X)
    (fun _ hx => regular_out q (sub hx) c)
  rw [sub_total,constant] at r
  exact r

end BHPT.PathCase.Engine
