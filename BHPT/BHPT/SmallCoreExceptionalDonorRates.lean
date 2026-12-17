module
public import BHPT.SmallCoreAssistedLargeStock

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {w : Nat}

/-- Only actual named edges with an endpoint at this donor and the
other in its palette enter its donor account. -/
theorem targets_into_perm {E F : List (Edge w)} (P : E.Perm F)
    (R : List (Fin w)) (x : Fin w) : (targetsInto E R x).Perm (targetsInto F R x) :=
  ((P.filter _).map _).filter _

theorem targets_into_empty (E : List (Edge w)) (R : List (Fin w)) (x : Fin w)
    (xo : x∈R) (off : ∀ e∈E,¬onPanel R e) : targetsInto E R x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hm
  obtain ⟨found,group⟩ := List.mem_filter.mp hm
  obtain ⟨e,prior,identified⟩ := List.mem_map.mp found
  obtain ⟨em,anchor⟩ := List.mem_filter.mp prior
  have ey : y∈R := of_decide_eq_true group
  have atX : endpoint e x := (of_decide_eq_true anchor : x=e.low ∨ x=e.high)
  have atY : endpoint e y := identified ▸ other_is_endpoint x e
  have xy : x≠y := by
    rw [←identified]
    rcases atX with h|h
    · simpa [other,h] using e.low_ne_high
    · simp [other,h,e.low_ne_high.symm]
  apply off e em
  unfold onPanel endpoint at *
  grind

end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.Regular.Layout.LargeStock
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)
variable {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}

theorem donor_rate_world (B : Z.LargeStock M done jobs) (x : Fin (m+1+p)) (xm : x∈W) :
    (targetsInto (Z.internalDebits++B.prev) W x).length≤M.donorThreshold+b := by
  have ignored : targetsInto B.ignored W x=[] := targets_into_empty _ _ _ xm (fun e hm scope =>
    B.ignoredOff e hm ⟨List.mem_append_right _ scope.1,List.mem_append_right _ scope.2⟩)
  have cut : targetsInto B.cut.physical.paid W x=[] := targets_into_empty _ _ _ xm (fun e hm scope =>
    M.outsideW _ scope.1 (clique_iff_onPanel.mp (mem_debitForest.mp (B.cut.physical.physical hm)).1).1)
  have same := (targets_into_perm B.named W x).length_eq
  conv at same => rhs; rw [target_into_append,ignored,List.nil_append,target_into_append,cut,List.append_nil]
  rw [same]
  exact B.donor x xm

end BHPT.SmallCore.Regular.Layout.LargeStock
