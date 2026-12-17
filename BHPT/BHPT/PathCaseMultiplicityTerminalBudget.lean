module
public import BHPT.PathCaseMultiplicityTerminal

@[expose] public section

/-! Use the existing rounding scalar budget on every admitted
chronology of the actual rank-padded experiment. -/
namespace BHPT.PathCase
open Coins Nibble Binary
variable {v m : Nat} {G : Hypergraph v m} {ι : Type}
variable {B D N K : Nat} {Rows : List (TrackedRow v m)} {L : List ι}
    {T : ι→ProductTest v m} {U : ι→List (Fin v)} {C Ucap Tcap η : Rat}

theorem chronological_terminal_budget
    (P : RoundingSchedule B D C Ucap Tcap η) (C1 : 1≤C)
    (A : CalibratedHistorySpec G P.J B N K Rows L T U P.surv P.lam
      P.rowNoise (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise
      (Tcap*energyConstant B C*P.lam*P.lam*(N:Rat)))
    (z : List (History G)×Rat) (hz : z∈histories (A.steps.map BoundedStep.trial) (initial G,[]))
    (ok : passes (A.steps.map BoundedStep.guard) z.1=true)
    (y : History G) (last : z.1.getLast?=some y) (i : ι) (hi : i∈L)
    (shape : ∀ t∈T i,t.length≤B) (boxed : ∀ t∈T i,∀ f∈t,f.Boxed C)
    (cover : ∀ t∈T i,∀ f∈t,f.site∈U i)
    (degree : ∀ x∈U i,count (T i) (fun t=>hasSite t x)≤D)
    (size : ((U i).length:Rat)≤Ucap*(N:Rat)) :
    Box (actualTest y.1 (T i)-referenceTest (T i)) (η*(N:Rat)) := by
  have N0 : 0≤(N:Rat) := Rat.natCast_nonneg
  have C0 : 0≤C := by grind
  have fw0 : 0≤finalWidth B D C := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg C0)) Rat.natCast_nonneg
  have s0 := Rat.pow_nonneg (n:=P.J) (Rat.le_of_lt P.surv0)
  have step := Rat.mul_le_mul_of_nonneg_left size (Rat.mul_nonneg fw0 s0)
  have total := Rat.mul_le_mul_of_nonneg_right P.totalBudget N0
  have h := A.terminal_original_test (Rat.mul_nonneg (Rat.le_of_lt P.u0) N0)
    D C C1 z hz ok y last i hi shape boxed cover degree
  apply h.weaken
  unfold finalWidth at step total
  grind

end BHPT.PathCase
