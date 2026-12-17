module
public import BHPT.SmallCoreRawLedger

@[expose] public section

namespace BHPT.SmallCore
open Regular

def RawLedger.restrict {F : Family a} {G : Family b} {n spare T₀ T : Nat} {ε : Rat}
    (C : RawLedger G n spare T₀ T ε) (r : Refinement F G) : RawLedger F n spare T₀ T ε :=
  { C with restore := r.trans C.restore }

private theorem unit_core_zero : unitTree.coreExcess=0 := by decide +kernel

private theorem units_preserve_core (F : Family g) (k : Nat) :
    coreStock (Family.append F (fun _ : Fin k => unitTree))=coreStock F := by
  unfold coreStock Series
  rw [List.ofFn_add,List.sum_append]
  change (List.ofFn fun i => ((Family.append F (fun _ : Fin k => unitTree)) (i.castAdd k)).coreExcess).sum +
    (List.ofFn fun j => ((Family.append F (fun _ : Fin k => unitTree)) (j.natAdd g)).coreExcess).sum=_
  simp only [append_left_cell,append_right_cell,unit_core_zero]
  change Series (fun i => (F i).coreExcess) + Series (fun _ : Fin k => 0) = _
  rw [series_const,Nat.mul_zero,Nat.add_zero]
  rfl

private theorem cast_sparse {c e n : Nat} (F : Family g) (he : 0<e)
    (budget : (e*c)*coreStock F≤n*n) :
    (exceptionalMass c F : Rat) ≤ gap e * (n : Rat) * (n : Rat) := by
  have h := Rat.natCast_le_natCast.mpr (aggregate_exceptional_budget c e n F budget)
  simp only [Rat.natCast_mul] at h
  have ep : 0<(e:Rat) := Rat.natCast_pos.mpr he
  have h' := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr ep))
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt ep), Rat.one_mul] at h'
  simpa only [gap,Rat.mul_assoc] using h'

/-- Starting with an actual possibly-unsaturated family, add one-edge
guests only to close the budget. Their core excess is zero, and the
normalization receipt returned is restricted to the original family. -/
theorem aggregate_raw_ledger (F : Family g) (n spare I e : Nat) (fit : Fits n F)
    (large : 1≤n) (intensityPos : 0<I) (ePos : 0<e) (sep : 2*spare≤n)
    (budget : (e*(2*I))*coreStock F≤n*n) :
    Nonempty (RawLedger F n spare (n/(2*I)) (n/I) (gap e)) := by
  let k := hostBudget n - totalEdges F
  let G : Family k := fun _ => unitTree
  let H := Family.append F G
  have htotal : totalEdges H = (2*n+1)*n := by
    change totalEdges (Family.append F G)=_
    rw [Family.total_append,total_units]
    calc
      totalEdges F+k = hostBudget n := Nat.add_sub_of_le fit.2
      _ = (2*n+1)*n := Nat.mul_comm _ _
  have hfit (i : Fin (g+k)) : (H i).size≤n := by
    induction i using Fin.addCases with
    | left i => simpa only [H,append_left_cell] using fit.1 i
    | right i => simpa only [H,append_right_cell,G,unitTree_size] using large
  have aCore : ∀ k ≤ n, ∀ s, (2*I)*s ≤ k → s≤n/(2*I) := by
    intro k hk s hs
    apply (Nat.le_div_iff_mul_le (show 0<2*I by omega)).mpr
    exact Nat.le_trans (Nat.mul_comm s (2*I) ▸ hs) hk
  have tCore : 2*(n/(2*I))≤n/I := by
    apply (Nat.le_div_iff_mul_le intensityPos).mpr
    calc
      2*(n/(2*I))*I = (n/(2*I))*2*I := by rw [Nat.mul_comm 2 (n/(2*I))]
      _ = (n/(2*I))*(2*I) := Nat.mul_assoc _ _ _
      _ ≤ n := Nat.div_mul_le_self n (2*I)
  have hstock : coreStock H=coreStock F := units_preserve_core F k
  obtain ⟨Z⟩ := raw_ledger H n spare (2*I) (n/(2*I)) (n/I) (gap e)
    hfit htotal aCore tCore sep (cast_sparse H ePos (hstock.symm ▸ budget))
  let r : Refinement F H := namedRefinement _ _ (fun i => i.castAdd k)
    (fun h => Fin.ext (congrArg (fun x : Fin (g+k) => x.val) h))
    (fun i => (append_left_cell i).symm)
  exact ⟨Z.restrict r⟩

namespace Regular

/-- The genuine normalized input together with the checked regular bin
dispatch, using a caller-selected inverse exceptional allowance e.
The later physical placement bounds can impose stronger restrictions on e. -/
theorem aggregate_dispatch (F : Family g) (n spare e R κ : Nat) {δ β β' : Rat}
    (rates : Rates R κ δ β β' (gap e)) (fit : Fits n F)
    (large : threshold R≤n) (ePos : 0<e)
    (sep : 2*spare≤n) (budget : (e*(2*intensity R))*coreStock F≤n*n) :
    ∃ C : RawLedger F n spare (n/(2*intensity R)) (n/intensity R) (gap e),
      Nonempty (Dispatched (sort_family C.regular) (sortedMarks C.regular C.marked) n
      (lastBin (totalEdges C.ordinary) n) R κ δ β β'
      (passive (totalEdges C.ordinary) n)) := by
  have rpos : 0<R := Nat.lt_of_lt_of_le (by decide) rates.big
  have ipos : 0<intensity R := Nat.mul_pos (show 0 < (8:Nat) by decide)
    (Nat.mul_pos (Nat.mul_pos (show 0 < (22000:Nat) by decide) (Nat.pow_pos rpos))
      (BlockClass.blockQ_pos rpos))
  have nPos : 1≤n := Nat.le_trans ipos (Nat.le_trans (Nat.le_max_right _ _) large)
  obtain ⟨C⟩ := aggregate_raw_ledger F n spare (intensity R) e fit nPos ipos ePos sep budget
  exact ⟨C, compile_regular C.ledger rates large⟩

end Regular
end BHPT.SmallCore
