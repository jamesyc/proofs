module
public import BHPT.AtomBulkFinishGateWage

@[expose] public section

/-! # The second boundary can be ignored by the lower degree estimate

The total cost of retaining it in the signed version is at most
the actual two-ended count already paid on the upper arm test. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

open scoped Classical in
theorem per_contact (a) (z : Fin v) :
    let rate := if B.primaryAt a z then (1:Rat) else 0
    let all := (((List.finRange (B.job a).fixed).map fun i => contact (B.job a) i z).sum:Rat)
    let both := (((List.finRange (B.job a).fixed).map fun i => dualContact (B.job a) i z).sum:Rat)
    0≤all-rate ∧ all-rate≤both := by
  intro rate all both
  have all0 : 0≤all := Rat.natCast_nonneg
  have r0 : 0≤rate := by unfold rate;split <;> decide
  have b0 : 0≤both := Rat.natCast_nonneg
  have rate1 : rate≤all := by
    unfold rate
    split
    · next h =>
      have k : contact (B.job a) ((B.cell a).root.primaryIndex h.1) z=1 := by
        have eq := h.2
        rw [RootedBulk.start,dite_eq_left h.1] at eq
        exact ite_eq_left eq
      have n := Tariff.point (List.mem_finRange ((B.cell a).root.primaryIndex h.1))
        (fun i => contact (B.job a) i z)
      rw [k] at n
      exact (show (1:Rat)≤all by simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr n)
    exact all0
  refine ⟨by grind,?_⟩
  by_cases two : 2≤(B.job a).fixed
  · have eq : both=all := by
      simp only [both,all,dualContact,contact,two,true_and]
    grind
  by_cases att : 0<(B.job a).fixed
  · have eq : all=rate := by
      let i := (B.cell a).root.primaryIndex att
      have lone : List.finRange (B.job a).fixed=[i] := by
        obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp
          (show (List.finRange (B.job a).fixed).length=1 by rw [List.length_finRange];omega)
        have same : u=i := List.mem_singleton.mp (eq ▸ (List.mem_finRange i)) |>.symm
        rw [eq,same]
      unfold all rate
      rw [lone,List.map_singleton,List.sum_singleton,contact]
      have k : (B.job a).anchor i=z ↔ B.primaryAt a z := by
        rw [primaryAt,RootedBulk.start,dite_eq_left att]
        exact ⟨fun h => ⟨att,h⟩,And.right⟩
      by_cases g : B.primaryAt a z
      · rw [ite_eq_left g,ite_eq_left (k.mpr g),Rat.natCast_ofNat]
      rw [ite_eq_right g,ite_eq_right (fun h => g (k.mp h)),Rat.natCast_ofNat]
    grind
  have h : all=0 := by
    have empty : List.finRange (B.job a).fixed=[] := List.eq_nil_of_length_eq_zero
      (List.length_finRange.trans (Nat.eq_zero_of_not_pos att))
    unfold all;rw [empty,List.map_nil,List.sum_nil,Rat.natCast_ofNat]
  grind

theorem primary_gap (cost : D.Costed w v limit) (z : Fin v) :
    0≤(B.contacts z:Rat)-B.primaryCount z ∧
    (B.contacts z:Rat)-B.primaryCount z≤(B.duals z:Rat) := by
  classical
  unfold primaryCount contacts duals
  rw [B.source_paid cost,PinColor.cast_sum_nat,PinColor.cast_sum_nat,
    List.map_map,List.map_map,←rat_sum_map_sub]
  simp only [Rat.mul_one]
  exact ⟨sum_nonneg _ _ (fun a _ => (B.per_contact a z).1),
    rat_sum_map_le _ _ _ (fun a _ => (B.per_contact a z).2)⟩

theorem contacts_signed (cost : D.Costed w v limit) (z : Fin v) :
    Box ((B.contacts z:Rat)-B.primaryCount z)
      (B.hostLedger z (fun i => (D i).linkDegree):Rat) := by
  obtain ⟨l,h⟩ := B.primary_gap cost z
  have cap : B.duals z≤B.hostLedger z (fun i => (D i).linkDegree) :=
    R.dual_ports cost B.label z
  have p := Rat.natCast_nonneg (a:=B.hostLedger z (fun i => (D i).linkDegree))
  exact ⟨Rat.le_trans (by grind) l,
    Rat.le_trans h (Rat.natCast_le_natCast.mpr cap)⟩

end BulkBoard
end BHPT.AtomPrep.PinMerge
