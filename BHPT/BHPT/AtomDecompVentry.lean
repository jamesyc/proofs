module
public import BHPT.AtomDecompUtails

@[expose] public section

/-! Unnormalized signed observations at indexed positions. Width
zero is permitted, in particular on every unused position of a
restricted guest or mark catalogue. -/
namespace BHPT.AtomPrep.PinSample.Meter.Card
open Coins Nibble
variable {α : Type}

def priced (w : Rat) (f : α→Rat) (w0 : 0≤w)
    (cap : ∀ x,Box (f x) w) : Card α where
  height := w
  nonneg := w0
  test x := if w=0 then 0 else f x/w
  unit x := by
    split
    · exact ⟨by decide,by decide⟩
    · next wn =>
        have wp := Rat.lt_of_le_of_ne w0 (Ne.symm wn)
        constructor
        · apply Rat.le_of_mul_le_mul_right _ wp
          rw [Rat.div_mul_cancel wn]
          have := (cap x).1
          grind
        · apply Rat.le_of_mul_le_mul_right _ wp
          rw [Rat.div_mul_cancel wn,Rat.one_mul]
          exact (cap x).2

theorem value_priced (w : Rat) (f : α→Rat) (w0 : 0≤w)
    (cap : ∀ x,Box (f x) w) : (priced w f w0 cap).value=f := by
  funext x
  change w*(if w=0 then 0 else f x/w)=f x
  split
  · next e =>
      have x0 := cap x
      rw [e,Rat.zero_mul]
      rw [e] at x0
      exact Rat.le_antisymm (by simpa only [Rat.neg_zero] using x0.1) x0.2
  · next ne => rw [Rat.mul_comm,Rat.div_mul_cancel ne]

theorem eval_position {n : Nat} (C : Fin n→Card α) (L : List α) :
    eval ((List.finRange n).map C) L=
    ((List.finRange n).map fun j => valueAt j.val (C j).value L).sum := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map]
    cases L with
    | nil =>
      change (0:Rat)=_
      simp only [valueAt,List.getElem?_nil,Option.elim_none,rat_sum_const,Rat.mul_zero]
    | cons x L =>
      rw [eval_head,ih,List.map_cons,List.sum_cons,List.map_map]
      rfl

variable [DecidableEq α]

theorem center_position {n : Nat} (C : Fin n→Card α) (A : List α) (nd : A.Nodup)
    (fit : n≤A.length) :
    center A ((List.finRange n).map C)=
      ((List.finRange n).map fun j =>
        (A.map (C j).value).sum*(A.length:Rat)⁻¹).sum := by
  rw [center,List.length_map,List.length_finRange]
  simp only [show eval ((List.finRange n).map C)=(fun L =>
    ((List.finRange n).map fun j => valueAt j.val (C j).value L).sum)
    from funext (eval_position C)]
  rw [uniform_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact uniform_slot_observable A n j.val nd fit j.isLt _

end BHPT.AtomPrep.PinSample.Meter.Card
