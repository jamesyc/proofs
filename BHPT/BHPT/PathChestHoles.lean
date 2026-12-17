module
public import BHPT.PathChestRegister

@[expose] public section

/-! Vacancy readings count actual graph edges, not merely slots
that the nibble retired without accepting a proposal. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy Coins
variable {b : Nat} {v : Data b} {x y z : Fin b} {c : Role}
  {k l : Rat} {P : Pages b} {Q : Volume b} {IO OI : Sheets b}

def hole (E : ArcStock b) (e : EdgeRef b) : Cue b :=
  ⟨e,contact E e.1 e.1.next e.2.1 e.2.2,fun _ => false⟩

theorem hole_raw (E : ArcStock b) (L : List (Trio b)) (e : EdgeRef b) :
    (hole E e).read L = true ↔
    contact E e.1 e.1.next e.2.1 e.2.2 = true ∧ real e ∉ bill L := by
  rw [real_mem,List.mem_flatMap]
  let flag := fun d => decide (e ∈ refs d)
  change ((L.find? flag).map (fun _ => false)).getD (contact E e.1 e.1.next e.2.1 e.2.2) = true ↔ _
  cases h : L.find? flag with
  | none =>
    have a : ¬ ∃ d ∈ L, e ∈ refs d := by
      rintro ⟨d,hd,p⟩
      exact (List.find?_eq_none.mp h d hd) (decide_eq_true p)
    simp [a]
  | some d =>
    have e₀ : decide (e ∈ refs d) = true := List.find?_some (p:=flag) h
    have a : ∃ d ∈ L, e ∈ refs d :=
      ⟨d,List.mem_of_find?_eq_some h,of_decide_eq_true e₀⟩
    simp [a]

theorem hole_read {E : ArcStock b} {L : List (Trio b)} (val : Valid E)
    (ok : Valid (residual E L)) (e : EdgeRef b) :
    (hole E e).read L = contact (residual E L) e.1 e.1.next e.2.1 e.2.2 := by
  apply Bool.eq_iff_iff.mpr
  rw [hole_raw,direction_iff val,direction_iff ok,residual_iff]
  rfl

theorem pay_total (B : Book b) (E : ArcStock b) (c : Role) (x y : Fin b) :
    (hole E (c,x,y)).forecast B =
      sideValue E c x y -
        total B.M (fun z => B.pay (rotate c x y z))*sideValue E c x y := by
  have h : ∀ d, B.pay d*(indicator false - sideValue E c x y) =
      -(B.pay d*sideValue E c x y) := by
    intro d
    rw [show indicator false = 0 from rfl];grind
  unfold Cue.forecast
  change sideValue E c x y + total B.M (fun z =>
    B.pay (rotate c x y z)*(indicator false - sideValue E c x y)) = _
  rw [←total_mul]
  have a : total B.M (fun z => B.pay (rotate c x y z)*(indicator false - sideValue E c x y)) +
      total B.M (fun z => B.pay (rotate c x y z)*sideValue E c x y) = 0 := by
    rw [←add_total]
    exact total_zero (fun _ _ => by rw [h];grind)
  grind

theorem load_unused (s : Split v) (a : Fractional v k l IO OI P Q)
    (hx : x ∈ v.I ++ v.O) (hy : y ∈ v.I ++ v.O) (c : Role)
    (off : contact v.E c c.next x y ≠ true) : load v P Q c x y = 0 := by
  refine total_zero ?_
  intro z hz
  by_cases e : 0 < payment v.I P Q (rotate c x y z)
  · have m := ((sheet s a).offer_iff _).mpr ⟨(cells_iff c).mpr ⟨hx,hy,hz⟩,e⟩
    have g := (sheet_live s a m).1
    have h : boundary v.E c x y z := by
      cases c with
      | x => exact g
      | y => exact (boundary_turn v.E .x z x y).trans g
      | z => exact (boundary_turn v.E .z x y z).symm.trans g
    exact False.elim (boundary_off off z h)
  · have t := (sheet s a).positive _ ((cells_iff c).mpr ⟨hx,hy,hz⟩)
    change 0 ≤ payment v.I P Q (rotate c x y z) at t
    grind

theorem vacant_eq (s : Split v) (a : Fractional v k l IO OI P Q)
    (hx : x ∈ v.I ++ v.O) (hy : y ∈ v.I ++ v.O) (c : Role) :
    (hole v.E (c,x,y)).forecast (sheet s a) = sideValue v.E c x y - load v P Q c x y := by
  rw [pay_total]
  change sideValue v.E c x y - load v P Q c x y*sideValue v.E c x y = _
  by_cases h : contact v.E c c.next x y
  · rw [sideValue,indicator,ite_eq_left h,Rat.mul_one]
  · rw [load_unused s a hx hy c h,Rat.zero_mul]

end BHPT.PathCase.Engine.Round
