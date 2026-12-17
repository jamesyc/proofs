module
public import BHPT.AtomDecompAIcombined
public import BHPT.AtomDecompACtests

@[expose] public section

/-! The ordinary color target is fixed by the chronological trial
laws on the actual job roster. It is independent of color samples,
slot vetoes, edge masks, and the (as yet unknown) anchor labels. -/
namespace BHPT.AtomPrep.PinMerge
open Binary Nibble Coins AtomDecomposition Decomp
variable {v g K c : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    {κ M : Rat}

structure SeatPlan (R : D.Expansion) (v : Nat) where
  p : Rat
  law : Fin D.jobs.length→EdgeLaw v
  trials : ∀ a,TrialBounds (law a) p

namespace SeatPlan
variable (S : SeatPlan R v)

def witness (a : Fin D.jobs.length) : Fin v := ⟨0,(S.trials a).order_pos⟩

abbrev Seat (a : Fin D.jobs.length) := BulkSeed.Site (R:=R) (S.witness a) a

noncomputable def side (a : Fin D.jobs.length) (x : S.Seat a) :=
  (BulkSeed.rooted (R:=R) (S.witness a) a).polarity (S.trials a) x.val

noncomputable def profile (a : Fin D.jobs.length) (x : S.Seat a) : EdgeLaw v :=
  (S.law a).orient (S.side a x)

noncomputable def row (a : Fin D.jobs.length) (y : Fin v) :=
  ((List.finRange _).map fun x : S.Seat a => (S.profile a x).first y).sum

noncomputable def demand (i : Fin g) (y : Fin v) :=
  ((D.atGuest i).map fun a => S.row a y).sum*(v:Rat)⁻¹

theorem charged (i : Fin g) {a} (m : a∈D.atGuest i) :
    (List.finRange ((BulkSeed.emptyRow (R:=R) (S.witness a) a).free)).length=
      (D.chamber i a).length := by
  obtain ⟨A,e⟩ := D.within ((mem_vertices (P:=D.here i)).mp m)
  rw [List.length_finRange,R.free,D.chamber_eq e]
  exact congrArg (fun x => x.2.free.length) e

theorem row_bound (limits : ∀ a,(S.law a).Envelope κ M)
    (i : Fin g) (y : Fin v) (a) (m : a∈D.atGuest i) :
    S.row a y≤((D.chamber i a).length:Rat)*(2-κ) := by
  have t := rat_sum_map_le (List.finRange _) (fun x : S.Seat a => (S.profile a x).first y)
    (fun _ => 2-κ) (fun x _ => (((limits a).turn (S.side a x)).left y).2)
  rw [rat_sum_const,S.charged i m] at t
  exact t

theorem row_nonneg (a) (y : Fin v) : 0≤S.row a y :=
  sum_nonneg _ _ (fun x _ => Rat.le_of_lt ((S.profile a x).first_pos y))

theorem nonneg (i : Fin g) (y : Fin v) : 0≤S.demand i y :=
  Rat.mul_nonneg (sum_nonneg _ _ (fun a _ => S.row_nonneg a y))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))))

theorem area (limits : ∀ a,(S.law a).Envelope κ M) (i : Fin g) (y : Fin v) :
    S.demand i y≤SSeat.unit v κ*((D.seats i).length:Rat) := by
  have e := rat_sum_map_le (D.atGuest i) (fun a => S.row a y)
    (fun a => (2-κ)*((D.chamber i a).length:Rat))
    (fun a m => by rw [Rat.mul_comm (2-κ)]; exact S.row_bound limits i y a m)
  have a := Rat.mul_le_mul_of_nonneg_right e
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))))
  rw [rat_sum_map_scale] at a
  refine Rat.le_trans a ?_
  simp only [seats,List.length_flatMap,SSeat.unit,PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  grind

end SeatPlan

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable def before : SeatPlan R v :=
  ⟨B.p,fun a => (B.cell a).source,fun a => (B.cell a).trials⟩

theorem before_exact (i : Fin g) (y : Fin v) :
    B.before.demand i y=B.ideal i y (fun _ _ => 1)*(v:Rat)⁻¹ := by
  unfold SeatPlan.demand ideal total
  apply congrArg (·*(v:Rat)⁻¹)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold SeatPlan.row
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change (B.before.profile a x).first y=1*((B.cell a).source.orient
    ((B.cell a).root.polarity (B.cell a).trials x.val)).first y
  rw [Rat.one_mul,B.shape]
  rfl

end BulkBoard
end BHPT.AtomPrep.PinMerge
