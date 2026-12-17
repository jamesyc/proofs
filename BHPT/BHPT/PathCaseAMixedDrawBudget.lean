module
public import BHPT.PathCaseAColorBudget

@[expose] public section

namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor
variable {v g c : Nat}

/-- No endpoint independence is used: overlap of two measured gates would
mean they share a literal raw address. Column keys are distinct guests. -/
theorem column_marks_disjoint (I : List (Fin g)) (nd : I.Nodup) (Z : List (Fin v))
    (i j : Fin I.length) (a : Address v g)
    (h : a∈markAddresses (columnMark (I.get i) Z))
    (k : a∈markAddresses (columnMark (I.get j) Z)) : i=j := by
  obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨b',hb',haa⟩ := List.mem_flatMap.mp k
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨z',_,rfl⟩ := List.mem_map.mp hb'
  have same := (fiber_of_member.mp ha).symm.trans (fiber_of_member.mp haa)
  have e := congrArg Prod.fst (Sum.inr.inj same)
  exact Fin.ext ((List.nodup_iff_eq_of_getElem_eq.mp nd) i.val j.val i.isLt j.isLt e)

/-- Row keys are distinct physical sites; equality of their canonical
unordered edges with a shared fixed vertex forces equal varying sites. -/
theorem row_marks_disjoint (x : Fin v) (Y : List {y : Fin v // x≠y}) (nd : Y.Nodup)
    (i j : Fin Y.length) (a : Address v g)
    (h : a∈markAddresses [(.inl (Edge.ofDistinct x (Y.get i).val (Y.get i).property),true)])
    (k : a∈markAddresses [(.inl (Edge.ofDistinct x (Y.get j).val (Y.get j).property),true)]) : i=j := by
  unfold markAddresses at h k
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at h k
  have e := Sum.inl.inj ((fiber_of_member.mp h).symm.trans (fiber_of_member.mp k))
  have val : (Y.get i).val=(Y.get j).val := by
    have h := congrArg (fun (q : Edge v)=>q.val) e
    unfold Edge.ofDistinct at h
    split at h <;> split at h
    · exact (Prod.mk.inj h).2
    · exact False.elim ((Y.get i).property (Prod.mk.inj h).2.symm)
    · exact False.elim ((Y.get i).property (Prod.mk.inj h).1.symm)
    · exact (Prod.mk.inj h).1
  exact Fin.ext ((List.nodup_iff_eq_of_getElem_eq.mp nd) i.val j.val i.isLt j.isLt (Subtype.ext val))

namespace P3Read

/-- Explicit mixed outer energy, including the marker coordinates.
The middle/late budgets are unchanged by markers (which are constants
after the outer draw). The finite arithmetic gate is A*M≤sampleScale. -/
theorem early_from_roster (X : P3Read v g c) (P : BulkPaint v g c)
    (H : List (HubPlacement v g)) (names : P.bank.named (rosterHome H))
    (D M k A : Nat) (v0 : 0<v) (M0 : 0<M) (A0 : 0<A)
    (degree : ∀ a,(rosterIncidence H a).length≤D)
    (cal : X.column.Calibrated M)
    (width : X.column.arity*(2*((D+1)^2)^2)+1≤A)
    (total : X.column.arity*(2*((D+1)^2)^2)+2*k≤A)
    (few : ∀ i,(X.markers i).length≤k)
    (once : ∀ a i j,a∈markAddresses (X.markers i)→a∈markAddresses (X.markers j)→i=j)
    (small : A*M≤sampleScale v) :
    VerifiedReadBudget (coordinates v g) (X.early P) (sampleScale v) := by
  let z := X.column.arity*(2*((D+1)^2)^2)
  let L := (z:Rat)*X.column.cap
  let T := (X.column.count:Rat)*((z:Rat)*X.column.cap)
  have L0 : 0≤L := Rat.mul_nonneg Rat.natCast_nonneg X.column.cap0
  have wh (a : NativePort v g) : addressWidth (X.column.early P) a≤L := by
    have w : (D+1)^2≤((D+1)^2)^2 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right
        (Nat.pow_pos (n:=2) (show 0<D+1 by omega)) (show 1≤2 by decide)
    have p := Nat.mul_le_mul_left X.column.arity (Nat.mul_le_mul_left 2 w)
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr p) X.column.cap0)
    apply X.column.column_width _ _ _ (rosterIncidence H) (roster_incidence_coverage H) D degree 2 a
      (atomPair (literalPort a))
    intro t ht
    rw [BulkWire.early_support] at ht
    exact pair_reverse (hub_incidence_symm _) (native_forecast_proxy P.bank _ names _ _ ht)
  have th : rangeTotal (allNativePorts v g) (X.column.early P)≤T := by
    apply X.column.column_total _ _ _ (addresses_nodup ..)
    intro t
    rw [BulkWire.early_support]
    have w := native_input_ports_count P.bank (rosterHome H) names (rosterIncidence H)
      (roster_incidence_coverage H) D degree _ (addresses_nodup ..) t.atPort.1
    apply Nat.le_trans _ w
    apply List.Nodup.length_le_of_subset ((addresses_nodup ..).filter _)
    intro x hx
    obtain ⟨m,h⟩ := List.mem_filter.mp hx
    simp only [decide_eq_true_eq] at h
    exact List.mem_filter.mpr ⟨m,decide_eq_true h⟩
  let R := T+(X.column.count:Rat)*((2*k:Nat):Rat)*X.column.cap
  have R0 : 0≤R := Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg L0)
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) X.column.cap0)
  have V := Rat.natCast_pos.mpr v0
  have capW : L+X.column.cap≤((A*M:Nat):Rat)/(v:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ V
    rw [Rat.div_mul_cancel (Rat.ne_of_gt V),Rat.natCast_mul]
    have h := Rat.mul_le_mul_of_nonneg_left cal.2.1
      (show 0≤(z:Rat)+1 from Rat.add_nonneg Rat.natCast_nonneg (by decide))
    have yy := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr width)
      (Rat.natCast_nonneg (a:=M))
    rw [Rat.natCast_add,Rat.natCast_ofNat] at yy
    unfold L
    exact Rat.le_trans (by simpa only [Rat.add_mul,Rat.one_mul,Rat.mul_assoc,Rat.mul_comm X.column.cap (v:Rat)] using h) yy
  have capT : R≤((A*M:Nat):Rat) := by
    rw [Rat.natCast_mul]
    have h := Rat.mul_le_mul_of_nonneg_left cal.2.2
      (show 0≤(z:Rat)+((2*k:Nat):Rat) from Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    have yy := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr total)
      (Rat.natCast_nonneg (a:=M))
    rw [Rat.natCast_add] at yy
    exact Rat.le_trans (show R≤((z:Rat)+((2*k:Nat):Rat))*(M:Rat) from by
      unfold R T z at *
      grind only) yy
  have fit := sample_amplification_fits v (A*M) v0 (Nat.mul_pos A0 M0) small _ _ R0 capW capT
  apply X.early_budget P k _ L T L0 _ th few once fit.1 fit.2
  intro a
  cases a with
  | inl x => exact wh _
  | inr _ => exact L0

end P3Read
end BHPT.PathCase.RawThin
