module
public import BHPT.PathCaseMultiplicityChart
public import BHPT.PathCaseMultiplicityStageB

@[expose] public section

/-! The final quantitative A.5/Stage B handoff is expressed on the
actual one combined experiment. A bad prefix that has no geometric
completion contributes no endpoint hits. -/
namespace BHPT.PathCase.StageG
open Coins Nibble AtomPrep AtomPrep.Parity CPanel
variable {b m : Nat} {F : Family m} {B : (i : Fin m)→BarePacking (F i)} {C : Plans B}
local notation "V" => Fin (hostOrder b)

theorem choose_weighted_all_tickets {S : Type} (H : List (S×Rat)) (nonneg : ∀ h∈H,0≤h.2)
    (X : S→Exterior C b)
    (count : (tickets C).length≤(hostOrder b)^2) (N0 : 0<hostOrder b) (M : Rat) (M0 : 0≤M)
    (big : 16*M^12≤(hostOrder b:Rat))
    (success : S→Bool) (good : (1/16:Rat)<weightedEvent H success)
    (joint : ∀ xy∈distinctHostPairs b,∀ T : List (Ticket C),T.Nodup→T⊆tickets C→T.length=12→
      weightedEvent H (fun z=>T.all (fun a=>success z&&actualPairHit (X z) xy.1 xy.2 a))≤
        (M/(hostOrder b:Rat)^2)^12) :
    ∃ z∈H,success z.1=true ∧ ∀ x y,x≠y→
      (tickets C).countP (actualPairHit (X z.1) x y)≤fourthUp (hostOrder b)+11 := by
  classical
  let hit : V×V→S→Ticket C→Bool := fun xy z a=>success z&&actualPairHit (X z) xy.1 xy.2 a
  obtain ⟨z,hz,h,caps⟩ := combined_experiment_choice H nonneg (tickets C) (ticket_nodup C)
    (distinctHostPairs b) (hostOrder b) N0 count (distinct_host_pairs_cap b)
    M M0 big hit success good joint
  refine ⟨z,hz,h,?_⟩
  intro x y ne
  have e := caps (x,y) (distinct_host_pairs_mem x y ne)
  simp only [hit,h,Bool.true_and] at e
  exact Nat.le_of_lt_succ e

theorem choose_weighted_stage_B_count {S : Type} (H : List (S×Rat)) (nonneg : ∀ h∈H,0≤h.2)
    (X : S→Exterior C b)
    (count : (tickets C).length≤(hostOrder b)^2) (N0 : 0<hostOrder b) (M : Rat) (M0 : 0≤M)
    (big : 16*M^12≤(hostOrder b:Rat))
    (success : S→Bool) (good : (1/16:Rat)<weightedEvent H success)
    (joint : ∀ xy∈distinctHostPairs b,∀ T : List (Ticket C),T.Nodup→T⊆tickets C→T.length=12→
      weightedEvent H (fun z=>T.all (fun a=>success z&&actualPairHit (X z) xy.1 xy.2 a))≤
        (M/(hostOrder b:Rat)^2)^12) :
    ∃ z∈H,success z.1=true ∧ ∀ x y,x≠y→
      (allSevenPairs (X z.1)).countP (pairTest x y)≤fourthUp (hostOrder b)+11 := by
  obtain ⟨z,hz,ok,cap⟩ := choose_weighted_all_tickets H nonneg X count N0 M M0 big success good joint
  exact ⟨z,hz,ok,crop_hit_to_seven (X z.1) _ cap⟩

theorem choose_weighted_stage_B {S : Type} (H : List (S×Rat)) (nonneg : ∀ h∈H,0≤h.2)
    (base : Exterior C b) (X : S→Exterior C b)
    (rows : m≤hostOrder b) (N0 : 0<hostOrder b) (M : Rat) (M0 : 0≤M)
    (big : 16*M^12≤(hostOrder b:Rat))
    (success : S→Bool) (good : (1/16:Rat)<weightedEvent H success)
    (joint : ∀ xy∈distinctHostPairs b,∀ T : List (Ticket C),T.Nodup→T⊆tickets C→T.length=12→
      weightedEvent H (fun z=>T.all (fun a=>success z&&actualPairHit (X z) xy.1 xy.2 a))≤
        (M/(hostOrder b:Rat)^2)^12) :
    ∃ z∈H,success z.1=true ∧ ∀ x y,x≠y→
      (allSevenPairs (X z.1)).countP (pairTest x y)≤fourthUp (hostOrder b)+11 := by
  exact choose_weighted_stage_B_count H nonneg X (crop_count_le base rows) N0 M M0 big success good joint

/-- Paying the original parity leaves updates the residual graph only;
no multiplicity budget can be lost by replacing the exterior residual. -/
theorem parity_preserves_scattering (X Y : Exterior C b) (same : Y.image=X.image)
    (x y : V) :
    (allSevenPairs Y).countP (pairTest x y)=(allSevenPairs X).countP (pairTest x y) := by
  have e : endsAt Y=endsAt X := by
    funext a
    simp only [endsAt,startAt,stopAt,same]
  simp only [allSevenPairs,e]

end BHPT.PathCase.StageG
