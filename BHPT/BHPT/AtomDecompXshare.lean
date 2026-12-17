module
public import BHPT.AtomDecompWmenu

@[expose] public section

/-! Sharing the fee evenly among the actual witnesses gives an
exact signed receipt. It also works with repeated occurrences in a
two-generation roster, or with a query hitting several neighbors. -/
namespace BHPT.AtomPrep.Tariff
open Nibble Coins
variable {α : Type}

def portion (n : Nat) (q : Rat) := if n=0 then 0 else q/(n:Rat)

theorem portion_box {q w : Rat} (h : Box q w) (n : Nat) : Box (portion n q) w := by
  have p := h.1
  have u := h.2
  have w0 : 0≤w := by grind
  unfold portion
  split
  · exact ⟨by grind,w0⟩
  · next nz =>
      have one : 1≤(n:Rat) := Rat.natCast_le_natCast.mpr (show 1≤n by omega)
      have np : 0<(n:Rat) := by grind
      have s := Rat.mul_le_mul_of_nonneg_left one w0
      constructor <;> apply Rat.le_of_mul_le_mul_right _ np <;>
        rw [Rat.div_mul_cancel (Rat.ne_of_gt np)] <;> grind

def part (L : List α) (m : α→Bool) (q : Rat) (a : α) :=
  if m a then portion (L.filter m).length q else 0

theorem part_box (L : List α) (m : α→Bool) {q w : Rat} (h : Box q w) (a : α) :
    Box (part L m q a) w := by
  have s := h.1
  have t := h.2
  unfold part
  split
  · exact portion_box h _
  · exact ⟨by grind,by grind⟩

theorem part_exact (L : List α) (m : α→Bool) (q : Rat) :
    (L.map (part L m q)).sum=if L.any m then q else 0 := by
  unfold part
  rw [←sum_filter_as_ite,rat_sum_const]
  cases seen : L.any m with
  | false =>
    have z : L.filter m=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have yes : L.any m=true := List.any_eq_true.mpr ⟨a,(List.mem_filter.mp ha)⟩
      rw [seen] at yes; cases yes
    simp [z]
  | true =>
    obtain ⟨a,h,k⟩ := List.any_eq_true.mp seen
    have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨h,k⟩)
    rw [portion,ite_eq_right (Nat.ne_of_gt pos),Rat.mul_comm,
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))]
    rfl

end BHPT.AtomPrep.Tariff
