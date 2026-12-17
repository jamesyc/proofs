module
public import BHPT.PathCaseAMaskTrim
public import BHPT.PathCaseBInventory

@[expose] public section

/-! Feed the original fixed empty-star P3 read directly into the
variable-size A trim, without introducing a second estimated A row. -/
namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble BHPT.AtomPrep BHPT.AtomPrep.PinMerge
variable {v g c : Nat}

theorem RawStar.room_empty_count (i : Fin g) (G : Graph v) (f : Fin g→Fin v→Bool) :
    (RawStar.room i [] List.nodup_nil).physicalCount G f=(List.finRange v).countP (f i) := by
  rw [RawStar.room_reads,PathMenu.eligible,List.countP_eq_length_filter]
  simp

theorem RawStar.room_empty_forecast (i : Fin g) (p : Rat) (s : Fin g→Rat) (v0 : 0<v) :
    (RawStar.room (v:=v) i [] List.nodup_nil).forecast p s=s i := by
  have one := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have t : (RawStar.room (v:=v) i [] List.nodup_nil).targets=List.finRange v := by
    apply List.filter_eq_self.mpr
    intro x _
    simp [RawStar.room]
  rw [RawStar.forecast,t,List.length_finRange,one]
  simp [RawStar.room,prescribedWeight]

namespace RawThin.P3Outer
variable {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}

theorem measured_raw_slots (h : P3Outer L excluded Q P X δ p ρ s k)
    (i : Fin g) (v0 : 0<v) (b : RawQuery.neighbors (RawStar.room i [] List.nodup_nil)∈Q) :
    (s i-δ)*(v:Rat)≤((List.finRange v).countP (rawAllowed (raw h.tape) i):Rat) ∧
    ((List.finRange v).countP (rawAllowed (raw h.tape) i):Rat)≤(s i+δ)*(v:Rat) := by
  have e := raw_query _ b h
  change Box (((RawStar.room i [] List.nodup_nil).hits (raw h.tape)).length*(v:Rat)⁻¹-
    (RawStar.room i [] List.nodup_nil).forecast p s) δ at e
  rw [RawStar.actual_count,RawStar.room_empty_count,RawStar.room_empty_forecast i p s v0] at e
  have vpos := Rat.natCast_pos.mpr v0
  have id := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vpos)
  have a := Rat.mul_le_mul_of_nonneg_right e.1 (Rat.le_of_lt vpos)
  have b := Rat.mul_le_mul_of_nonneg_right e.2 (Rat.le_of_lt vpos)
  simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.mul_assoc _ (v:Rat)⁻¹ _,id,Rat.mul_one] at a b ⊢
  exact ⟨by grind,by grind⟩

theorem trim_actual_A (h : P3Outer L excluded Q P X δ p ρ s k)
    (v0 : 0<v) (queries : ∀ i,RawQuery.neighbors (RawStar.room i [] List.nodup_nil)∈Q)
    (goal : Fin g→Nat) (minStock rowCap colCap guardRow guardCol : Nat)
    (guard : Fin g→Fin v→Bool)
    (gRow : ∀ i,edits (List.finRange v) (rawAllowed (raw h.tape) i)
      (fun x => rawAllowed (raw h.tape) i x && guard i x)≤guardRow)
    (gCol : ∀ x,edits (List.finRange g) (fun i => rawAllowed (raw h.tape) i x)
      (fun i => rawAllowed (raw h.tape) i x && guard i x)≤guardCol)
    (low : ∀ i,minStock≤goal i)
    (lower : ∀ i,((goal i+guardRow:Nat):Rat)≤(s i-δ)*(v:Rat))
    (upper : ∀ i,(s i+δ)*(v:Rat)≤((goal i+rowCap:Nat):Rat))
    (money : g*rowCap<(minStock+1)*colCap) :
    ∃ free : Fin g→Fin v→Bool,
      (∀ i,(List.finRange v).countP (free i)=goal i) ∧
      (∀ i x,free i x=true→rawAllowed (raw h.tape) i x=true ∧ guard i x=true) ∧
      (∀ i,edits (List.finRange v) (rawAllowed (raw h.tape) i) (free i)≤guardRow+rowCap) ∧
      ∀ x,edits (List.finRange g) (fun i => rawAllowed (raw h.tape) i x) (fun i => free i x)≤guardCol+colCap := by
  let f := rawAllowed (raw h.tape)
  let c i x := f i x && guard i x
  have lo (i : Fin g) : goal i≤(List.finRange v).countP (c i) := by
    have a := Rat.natCast_le_natCast.mp (Rat.le_trans (lower i) (h.measured_raw_slots i v0 (queries i)).1)
    have b := countP_compare (List.finRange v) (f i) (c i)
    change goal i+guardRow≤(List.finRange v).countP (f i) at a
    have e := gRow i
    change edits (List.finRange v) (f i) (c i)≤guardRow at e
    omega
  have hi (i : Fin g) : (List.finRange v).countP (c i)≤goal i+rowCap := by
    have a := Rat.natCast_le_natCast.mp (Rat.le_trans (h.measured_raw_slots i v0 (queries i)).2 (upper i))
    have b : (List.finRange v).countP (c i)≤(List.finRange v).countP (f i) := by
      simp only [List.countP_eq_length_filter]
      exact List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) (fun x hx =>
        List.mem_filter.mpr ⟨List.mem_finRange x,(Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).1⟩)
    exact Nat.le_trans b a
  obtain ⟨T⟩ := AMaskTrim.choose c goal minStock rowCap colCap low lo hi money
  exact ⟨T.live,T.exact,(fun i x hx => Bool.and_eq_true_iff.mp (T.only i x hx)),
    (fun i => Nat.le_trans (edits_chain _ _ (c i) _) (Nat.add_le_add (gRow i) (T.row i))),
    (fun x => Nat.le_trans (edits_chain _ _ (fun i => c i x) _) (Nat.add_le_add (gCol x) (T.col x)))⟩

end RawThin.P3Outer
end BHPT.PathCase
