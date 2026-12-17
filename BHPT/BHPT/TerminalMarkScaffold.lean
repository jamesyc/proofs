module
public import BHPT.TerminalMarkInstall
public import BHPT.TerminalScaffoldPalette

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinColor Binary TerminalMoments
variable {g v K c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (P : BulkBoard R v c)

/-- Only genuine reverse hub ball and old scaffold occupancies can
erase marks at this host. The choice of the protection tape does not
affect this upper bound. -/
theorem lost_mark_count_scaffold (C : MarkedSlotColumn v g c) (k : BulkKeep v g)
    (pal : P.sparse=A.scaffoldPalette) (roster : P.bank.roster=A.hub) :
    lostMarkCount P C k≤(A.bound.fixedDegree+1)^P.reach+A.columnCap := by
  classical
  let Q := P.sparse.ground P.bank.roster P.reach
  let L := (List.finRange g).filter fun i => decide (¬Q.common i [C.origin]) && !(k (C.mark i))
  let M := (List.finRange g).filter fun i => decide (¬Q.common i [C.origin])
  have nd : L.Nodup := (List.nodup_finRange _).filter _
  have step : L.length≤M.length := List.Nodup.length_le_of_subset nd (by
    intro i hi
    obtain ⟨mi,yi⟩ := List.mem_filter.mp hi
    exact List.mem_filter.mpr ⟨mi,(Bool.and_eq_true_iff.mp yi).1⟩)
  have other : M.length≤(A.bound.fixedDegree+1)^P.reach+A.columnCap := by
    unfold M Q
    rw [pal,roster]
    exact A.scaffold_common_column P.reach C.origin
  exact Nat.le_trans step other

theorem lost_marks_scaffold (C : MarkedSlotColumn v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P.paint k)→Bool) (cap0 : 0≤C.cap)
    (pal : P.sparse=A.scaffoldPalette) (roster : P.bank.roster=A.hub) :
    Box (lostMarks P C d k ω) ((((A.bound.fixedDegree+1)^P.reach+A.columnCap:Nat):Rat)*C.cap) :=
  (lost_marks_bound P C d k ω).weaken
    (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (lost_mark_count_scaffold P C k pal roster)) cap0)

/-- A named finite order bound for this actual clipping bill. No
concentration or estimate of the hidden adaptive invoice is used. -/
def markedClipCutoff (D r q : Nat) (a ε : Rat) : Nat :=
  natCeil ((((D+1)^r+q:Nat):Rat)*2*a⁻¹/ε)+1

theorem lost_marks_at_cutoff (C : MarkedSlotColumn v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P.paint k)→Bool) (v0 : 0<v)
    (a ε : Rat) (a0 : 0<a) (ε0 : 0<ε) (cap : C.cap=2*a⁻¹*(v:Rat)⁻¹)
    (pal : P.sparse=A.scaffoldPalette) (roster : P.bank.roster=A.hub)
    (large : markedClipCutoff A.bound.fixedDegree P.reach A.columnCap a ε≤v) :
    Box (lostMarks P C d k ω) ε := by
  let b := (((A.bound.fixedDegree+1)^P.reach+A.columnCap:Nat):Rat)
  have ai : 0≤a⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  have εi : 0≤ε⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr ε0)
  have p0 : 0<v := v0
  have p := Rat.natCast_pos.mpr p0
  have c0 : 0≤C.cap := by
    rw [cap]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) ai) (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have h : b*2*a⁻¹/ε≤(v:Rat) := by
    have t := (natCeil_between (b*2*a⁻¹/ε)
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide)) ai) εi)).1
    exact Rat.le_trans t (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_succ _) large))
  have e := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt ε0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ε0)] at e
  have final : b*C.cap≤ε := by
    rw [cap]
    have q := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (Rat.inv_pos.mpr p))
    have inv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt p)
    grind
  exact (lost_marks_scaffold P C d k ω c0 pal roster).weaken final

end BHPT.AtomPrep.AtomDecomposition.TipBook
