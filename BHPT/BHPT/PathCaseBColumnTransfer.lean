module
public import BHPT.PathCaseBReadTransfer

@[expose] public section

namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble
variable {v g : Nat}

namespace RawColumn
variable (S : RawColumn v g)

def tests (f : Fin g→Fin v→Bool) : List (Fin g→Bool) :=
  S.flags.map (fun t i => f i t.1 == t.2)

def physicalCount (f : Fin g→Fin v→Bool) : Nat :=
  S.rows.countP (condition (S.tests f))

theorem condition_true (f : Fin g→Fin v→Bool) (i : Fin g) :
    condition (S.tests f) i=true ↔ ∀ a∈S.flags,f i a.1=a.2 := by
  simp [condition,tests,List.all_eq_true,List.all_map,Function.comp_def]

theorem actual_count (ω : RawAddress v g→Bool) :
    (S.hits ω).length=S.physicalCount (rawAllowed ω) := by
  rw [physicalCount,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [S.condition_true]
  constructor
  · intro h
    exact (S.mem_hits ω i).mp (List.mem_filter.mpr ⟨hi,h⟩) |>.2
  · intro h
    exact (List.mem_filter.mp ((S.mem_hits ω i).mpr ⟨hi,h⟩)).2

theorem payment_change (f f' : Fin g→Fin v→Bool) (e : Nat)
    (slots : ∀ x,edits S.rows (fun i => f i x) (fun i => f' i x)≤e) :
    S.physicalCount f≤S.physicalCount f'+S.flags.length*e ∧
    S.physicalCount f'≤S.physicalCount f+S.flags.length*e := by
  let U := S.flags.map (fun t => ((fun i => f i t.1 == t.2),(fun i => f' i t.1 == t.2)))
  have a : U.map Prod.fst=S.tests f := by simp [U,tests,List.map_map,Function.comp_def]
  have b : U.map Prod.snd=S.tests f' := by simp [U,tests,List.map_map,Function.comp_def]
  have changeC := pattern_change S.rows U
  dsimp only at changeC
  rw [a,b] at changeC
  have cost (F : List (Fin v×Bool)) :
      (F.map (fun t => edits S.rows (fun i => f i t.1 == t.2)
        (fun i => f' i t.1 == t.2))).sum≤F.length*e := by
    induction F with
    | nil => simp
    | cons h F ih =>
      have he : edits S.rows (fun i => f i h.1 == h.2) (fun i => f' i h.1 == h.2)≤e := by
        rcases h with ⟨x,bit⟩
        cases bit
        · have eq := edits_not S.rows (fun i => f i x) (fun i => f' i x)
          simpa using Nat.le_trans (Nat.le_of_eq eq) (slots x)
        · simpa using slots x
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have h : (U.map fun t => edits S.rows t.1 t.2).sum≤S.flags.length*e := by
    simpa only [U,List.map_map,Function.comp_def] using cost S.flags
  exact ⟨Nat.le_trans changeC.1 (Nat.add_le_add_left h _),
    Nat.le_trans changeC.2 (Nat.add_le_add_left h _)⟩

/-- Column forecasts are transported on the fixed original guest roster,
so this also works when the later odd passing pool is chosen adaptively
as the intersection of that roster with the free column at the hub. -/
theorem from_receipt {L : LeafRoster v g} {H : Graph v} {P : List (Fin v × Fin v)}
    {PC q : Nat} (R : LeafRoster.BReceipt (L:=L) (H:=H) P PC q)
    (ω : RawAddress v g→Bool) (s : Fin g→Rat) (ε : Rat) (v0 : 0<v)
    (u hc : Nat) (sa : ∀ x,edits S.rows (fun i => rawAllowed ω i x) (fun i => L.allowed i x)≤u)
    (c : ∀ x,L.headCount H R.bills x≤hc)
    (sample : Box (((S.hits ω).length:Rat)*(v:Rat)⁻¹-S.forecast s) ε) :
    let debit := S.flags.length*(u+hc)
    (S.forecast s-ε)*(v:Rat)-(debit:Rat)≤(S.physicalCount R.free:Rat) ∧
    (S.physicalCount R.free:Rat)≤(S.forecast s+ε)*(v:Rat)+(debit:Rat) := by
  have e := S.payment_change (rawAllowed ω) R.free (u+hc)
    (fun x => Nat.le_trans (edits_chain _ _ _ _) (Nat.add_le_add (sa x)
      (Nat.le_trans (R.free_column_debit x S.rows S.rowsDistinct) (c x))))
  rw [←S.actual_count] at e
  have el := Rat.natCast_le_natCast.mpr e.1
  have eu := Rat.natCast_le_natCast.mpr e.2
  simp only [Rat.natCast_add] at el eu
  have vn : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have nz := Rat.ne_of_gt vn
  have e0 : ((((S.hits ω).length:Rat)*(v:Rat)⁻¹-S.forecast s))*(v:Rat)=
      ((S.hits ω).length:Rat)-S.forecast s*(v:Rat) := by
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.mul_assoc,Rat.inv_mul_cancel _ nz,
      Rat.mul_one,Rat.sub_eq_add_neg]
  have U := Rat.mul_le_mul_of_nonneg_right sample.2 (Rat.le_of_lt vn)
  have V := Rat.mul_le_mul_of_nonneg_right sample.1 (Rat.le_of_lt vn)
  rw [e0] at U V
  rw [Rat.neg_mul] at V
  simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]
  constructor <;> grind

end RawColumn
end BHPT.PathCase
