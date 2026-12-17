module
public import BHPT.PathCaseAMixedEnrolled
public import BHPT.PathCaseP3Queries

@[expose] public section

namespace BHPT.PathCase.RawThin.P3Read
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor
variable {v g c D n d M C j : Nat} (R : PathColorRails v C j D n d M c)
    (P : BulkPaint v g c) (H : List (HubPlacement v g))

def FullBudgets (q : P3Read v g c) (P : BulkPaint v g c) (d : Nat) : Prop :=
    VerifiedReadBudget (coordinates v g) (q.early P) (sampleScale v) ∧
    (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (q.column.middle P d k) (sampleScale v)) ∧
    (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (q.column.late P d k ω) (sampleScale v))

private theorem one_wire_caps {L M : Nat} {x : Rat}
    (x0 : 0≤x) (s : L≤2*v) (fee : ((2*v:Nat):Rat)*x≤(M:Rat)) :
    (v:Rat)*x≤M ∧ (L:Rat)*x≤M := by
  have z : v≤2*v := by omega
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr z) x0) fee,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr s) x0) fee⟩

include R in
theorem column_budgets (names : P.bank.named (rosterHome H)) (rounds : P.rounds=n)
    (degree : ∀ a,(rosterIncidence H a).length≤D)
    (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) (Z : List (Fin v))
    (ink : Fin c) (f : Fin g→Rat) (cap : Rat) (c0 : 0≤cap)
    (bounds : ∀ i∈I,Box (f i) cap)
    (few : g≤2*v) (limit : Z.length+1≤2^(C*(v.log2.log2+1)^j))
    (tags : 2≤2^(C*(v.log2.log2+1)^j))
    (fee : ((2*v:Nat):Rat)*cap≤(M:Rat)) :
    FullBudgets (.columnQuery I nd y Z ink f cap c0 bounds) P d := by
  let X := P3Read.columnQuery I nd y Z ink f cap c0 bounds
  have len : I.length≤g := by
    have m := nd.length_le_of_subset (l₂:=List.finRange g) (fun _ _=>List.mem_finRange _)
    simpa only [List.length_finRange] using m
  have sh : X.column.Calibrated M := ⟨by change 0<(1:Nat); decide,one_wire_caps c0 (Nat.le_trans len few) fee⟩
  exact all_layer_budgets R X P H names rounds degree Z.length
    (fun i=>by change (columnMark (I.get i) Z).length≤Z.length; simp [columnMark])
    (fun a i j=>column_marks_disjoint I nd Z i j a) limit sh tags

include R in
theorem row_budgets (names : P.bank.named (rosterHome H)) (rounds : P.rounds=n)
    (degree : ∀ a,(rosterIncidence H a).length≤D)
    (i : Fin g) (x : Fin v) (Y : List {y : Fin v // x≠y}) (nd : Y.Nodup)
    (ink : Fin c) (f : Fin v→Rat) (cap : Rat) (c0 : 0≤cap)
    (bounds : ∀ y∈Y,Box (f y.val) cap)
    (tags : 2≤2^(C*(v.log2.log2+1)^j))
    (fee : ((2*v:Nat):Rat)*cap≤(M:Rat)) :
    FullBudgets (.rowQuery i x Y nd ink f cap c0 bounds) P d := by
  let X := P3Read.rowQuery i x Y nd ink f cap c0 bounds
  have ys : (Y.map Subtype.val).Nodup :=
    List.Pairwise.map _ (fun a b ne eq=>ne (Subtype.ext eq)) nd
  have len : Y.length≤v := by
    have m := ys.length_le_of_subset (l₂:=List.finRange v) (fun _ _=>List.mem_finRange _)
    simpa only [List.length_finRange,List.length_map] using m
  have sh : X.column.Calibrated M := ⟨by change 0<(1:Nat); decide,one_wire_caps c0 (by omega : Y.length≤2*v) fee⟩
  exact all_layer_budgets R X P H names rounds degree 1 (fun _=>by change (1:Nat)≤1; decide)
    (fun a i j=>row_marks_disjoint x Y nd i j a) tags sh tags

end BHPT.PathCase.RawThin.P3Read
