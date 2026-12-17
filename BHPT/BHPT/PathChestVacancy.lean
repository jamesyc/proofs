module
public import BHPT.PathChestShift

@[expose] public section

/-! Exact first fractional step: all crossing rectangles at once.
The omitted weights on crossing edges together with all untouched
inner edges form a balanced directed rational weighting. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat} {v : Data b} {M : List (Fin b)} {u d : Rat}

theorem triple_error {x s : Rat} (h : Small (d*s) x) (ds : 0 ≤ d) (ss : 0 ≤ s) :
    Small (3*d*s) x := by
  have e := Rat.mul_nonneg ds ss
  exact h.absorb (by grind)

theorem Adequate.cross (q : Adequate v M u d) (c : Role) :
    Wide v.I v.O (contact v.E c c.next) (u*u) ∧
    Wide v.O v.I (contact v.E c c.next) (u*u) := by
  have left := empty_arena q.legal q.richI q.i
  have right := empty_arena q.legal q.richO q.o
  have a := (left c).wide (right c.next) (Ne.symm c.neq) (by simp) q.density
  have z := (right c).wide (left c.next) (Ne.symm c.neq) (by simp) q.density
  rw [full_field,full_field] at a z
  exact ⟨a,z⟩

theorem Adequate.forward (q : Adequate v M u d) (c : Role) :
    ∃ W, Offset v.I v.O (contact v.E c c.next) (leave v c) (outer v c.next)
      v.ρ (36*d*(u*u)) W := by
  apply offset_exists (p:=v.p) q.ip q.op (Rat.mul_nonneg q.density q.density)
    (q.cross c).1 q.rate (inner_to_outer v q.ip q.op c)
  · intro x hx;exact regular_out q.degreeO (q.i hx) c
  · intro y hy
    have h := regular_in q.degreeI (q.o hy) c.next
    rw [degreeIn,c.next_prev] at h;exact h
  · intro x _;exact triple_error (q.leave_small c x) q.budget (mass0 _)
  · intro y _;exact triple_error (q.outer_small c.next y) q.budget (mass0 _)

theorem Adequate.backward (q : Adequate v M u d) (c : Role) :
    ∃ W, Offset v.O v.I (contact v.E c c.next) (outer v c) (enter v c.next)
      v.ρ (36*d*(u*u)) W := by
  apply offset_exists (p:=v.p) q.op q.ip (Rat.mul_nonneg q.density q.density)
    (q.cross c).2 q.rate (outer_to_inner v q.ip q.op c)
  · intro x hx;exact regular_out q.degreeI (q.o hx) c
  · intro y hy
    have h := regular_in q.degreeO (q.i hy) c.next
    rw [degreeIn,c.next_prev] at h;exact h
  · intro x _;exact triple_error (q.outer_small c x) q.budget (mass0 _)
  · intro y hy;exact q.enter_small c.next y hy

structure Corrected (v : Data b) (e : Rat) (IO OI : Role → Matrix b) : Prop where
  first : ∀ c, Offset v.I v.O (contact v.E c c.next) (leave v c) (outer v c.next) v.ρ e (IO c)
  second : ∀ c, Offset v.O v.I (contact v.E c c.next) (outer v c) (enter v c.next) v.ρ e (OI c)

theorem correct (q : Adequate v M u d) :
    ∃ IO OI, Corrected v (36*d*(u*u)) IO OI := by
  exact ⟨fun c => Classical.choose (q.forward c),fun c => Classical.choose (q.backward c),
    fun c => Classical.choose_spec (q.forward c), fun c => Classical.choose_spec (q.backward c)⟩

variable {IO OI : Role → Matrix b} {e : Rat}

theorem Corrected.inner (q : Corrected v e IO OI) (c : Role) (x) (hx : x ∈ v.I) :
    degreeOut v.E v.I c x + total v.O (IO c x) =
      degreeIn v.E v.I c x + total v.O (fun y => OI c.prev y x) := by
  rw [(q.first c).margins.rows x hx,(q.second c.prev).margins.cols x hx,c.prev_next]
  exact balanced _ _ _

theorem Corrected.exterior (q : Corrected v e IO OI) (c : Role) (x) (hx : x ∈ v.O) :
    total v.I (OI c x) = total v.I (fun y => IO c.prev y x) := by
  rw [(q.second c).margins.rows x hx,(q.first c.prev).margins.cols x hx,c.prev_next]

theorem crossed {α β : Type} {X : List α} {Y : List β} {G : α → β → Bool}
    {r : α → Rat} {s : β → Rat} {ρ : Rat} {W : α → β → Rat}
    (w : Offset X Y G r s ρ e W) (low : e < ρ) (high : ρ+e < 1)
    (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (edge : G x y = true) :
    0 < W x y ∧ W x y < 1 := by
  have h := w.band _ hx _ hy
  rw [edge,Coins.indicator,ite_eq_left rfl,Rat.mul_one] at h
  rcases h with ⟨a,z⟩
  constructor <;> grind

end BHPT.PathCase.Engine.Vacancy
