module
public import BHPT.AtomBulkFinishColumnReads

@[expose] public section

namespace BHPT.Coins
open Nibble
variable {α β : Type} [DecidableEq α]

/-- Before the outer keep choice the protected marker is a genuine
read. A signed single color term may be zeroed without widening its
range: its coefficient interval already includes zero. -/
def RangedRead.liveMark (R : RangedRead α) (a : α)
    (zero : ∀ ω,Box (R.eval ω) R.width) : RangedRead α where
  addresses := a::R.addresses
  eval ω := if ω a then 0 else R.eval ω
  reads ω σ agree := by
    dsimp only
    have h := agree a (by simp)
    rw [h,R.reads ω σ (fun x m => agree x (List.mem_cons_of_mem _ m))]
  width := R.width
  width_nonneg := R.width_nonneg
  range ω σ := by
    cases ω a <;> cases σ a <;> simp [Rat.zero_add]
    · exact R.range _ _
    · exact (zero _).2
    · have f := (zero σ).1
      grind
    · exact R.width_nonneg

/-- The middle and late rows only use the already chosen keep bit.
They consume exactly their old address and range budget. -/
def RangedRead.frozenMark (R : RangedRead α) (keep : Bool) : RangedRead α where
  addresses := R.addresses
  eval ω := if keep then 0 else R.eval ω
  reads ω σ agrees := by
    dsimp only
    rw [R.reads ω σ agrees]
  width := R.width
  width_nonneg := R.width_nonneg
  range ω σ := by
    cases keep
    · exact R.range _ _
    · change 0≤0+R.width
      simpa only [Rat.zero_add] using R.width_nonneg

theorem frozen_mark_width (L : List β) (R : β→RangedRead α) (keep : β→Bool) (a : α) :
    addressWidth (L.map fun i => (R i).frozenMark (keep i)) a=addressWidth (L.map R) a := by
  simp only [addressWidth,List.map_map,Function.comp_def,RangedRead.frozenMark]

theorem frozen_mark_total (U : List α) (L : List β) (R : β→RangedRead α) (keep : β→Bool) :
    rangeTotal U (L.map fun i => (R i).frozenMark (keep i))=rangeTotal U (L.map R) := by
  simp only [rangeTotal,List.map_map,Function.comp_def,RangedRead.frozenMark]

theorem live_mark_width_exact (L : List β) (R : β→RangedRead α) (mark : β→α)
    (zero : ∀ i ω,Box ((R i).eval ω) (R i).width) (a : α) :
    addressWidth (L.map fun i => (R i).liveMark (mark i) (zero i)) a =
      addressWidth (L.map R) a+
        (L.map fun i => if a=mark i ∧ a∉(R i).addresses then (R i).width else 0).sum := by
  unfold addressWidth
  rw [List.map_map,List.map_map,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,RangedRead.liveMark,List.mem_cons]
  by_cases h : a=mark i
  · subst a
    by_cases k : mark i∈(R i).addresses <;> simp [k,Rat.add_zero,Rat.zero_add]
  · simp [h,Rat.add_zero]

theorem live_mark_total_exact (U : List α) (nd : U.Nodup) (L : List β)
    (R : β→RangedRead α) (mark : β→α) (zero : ∀ i ω,Box ((R i).eval ω) (R i).width) :
    rangeTotal U (L.map fun i => (R i).liveMark (mark i) (zero i)) =
      rangeTotal U (L.map R)+
        (L.map fun i => if mark i∈U ∧ mark i∉(R i).addresses then (R i).width else 0).sum := by
  rw [←exact_width_double_count,←exact_width_double_count]
  rw [List.map_congr_left (fun a _ => live_mark_width_exact L R mark zero a),rat_sum_map_add]
  apply congrArg (fun t => ((U.map (addressWidth (L.map R))).sum)+t)
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases mem : mark i∈U
  · by_cases seen : mark i∈(R i).addresses
    · simp only [mem,seen,not_true_eq_false,and_false,ite_false]
      rw [List.map_congr_left (g:=fun _ => (0:Rat))
        (fun a _ => by
          by_cases h : a=mark i
          · subst a; simp [seen]
          · simp [h]),rat_sum_const,Rat.mul_zero]
    · let T := U.filter (fun a => decide (a=mark i))
      have perm : T.Perm [mark i] := by
        apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
        intro a
        simp [show (a∈U ∧ a=mark i) ↔ a=mark i from
          ⟨And.right,fun h => ⟨h.symm ▸ mem,h⟩⟩]
      simp only [mem,seen,not_false_eq_true,and_true,ite_true]
      have eq := sum_filter_as_ite U (fun a => decide (a=mark i)) (fun _ => (R i).width)
      simp only [decide_eq_true_eq] at eq
      rw [List.map_congr_left (g:=fun a => if a=mark i then (R i).width else 0)
        (fun a _ => by
          by_cases h : a=mark i
          · subst a; simp [seen]
          · simp [h]),←eq,rat_sum_perm perm]
      simp [Rat.add_zero]
  · rw [ite_eq_right (fun h => mem h.1)]
    rw [List.map_congr_left (g:=fun _ => (0:Rat))
      (fun a ha => by
        have ne : a≠mark i := fun h => mem (h ▸ ha)
        simp [ne]),rat_sum_const,Rat.mul_zero]

end BHPT.Coins
