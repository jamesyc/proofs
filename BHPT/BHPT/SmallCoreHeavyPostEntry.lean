module
public import BHPT.SmallCoreHeavyExpander
public import BHPT.SmallCoreHeavyWideGreedy

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
open RegularGreedy

/-- The menu, fee and state in a logged move all come from a single
actual paid transition. In particular the menu is not a lower subset
of the set of feasible hosts: it is exactly that entire set. -/
structure Entry (A : Source F T R) where
  state : Ledger F 4
  step : Task F 1 4
  paid : ready A.layout .directed state step
  host : {x // x∈options A.layout .directed state step}
  least : ∀ a∈options A.layout .directed state step,state.usage 3 host.val≤state.usage 3 a

namespace Entry
variable (e : Entry A)
noncomputable def menu := options A.layout .directed e.state e.step
noncomputable def move : Move b := ⟨e.host.val,e.step.increment 3,e.menu⟩
def fee : Charge F :=
  ⟨e.state.block,e.step.read.guest,e.step.original,(e.step.increment 3:Rat),Rat.natCast_nonneg⟩
noncomputable def dest := Chronology.next A.layout .directed e.state e.step e.paid e.host

theorem used : e.dest.usage 3=update (e.state.usage 3) e.move := rfl
theorem nd : e.menu.Nodup := options_nodup _ _ _ _
theorem many : (99:Rat)/100*(b:Rat)≤(e.menu.length:Rat) := by
  have h : sampleDenom 1 b≤e.menu.length := e.paid.2
  have z := Rat.le_trans (sample_denom_true 1 (by decide) b) (Rat.natCast_le_natCast.mpr h)
  rwa [Rat.mul_one] at z

theorem half : b/2≤e.menu.length := by
  have h := e.many
  have j := Rat.natCast_le_natCast.mp (show (b:Rat)≤((2*e.menu.length:Nat):Rat) by
    have z : 0≤(b:Rat) := Rat.natCast_nonneg
    push_cast
    grind)
  omega

theorem before {L : List (Task F 1 4)} {xs : List (Fin b)}
    (P : Phases A) (sub : L⊆P.all) (tr : Trace A.layout .directed A.start L xs e.state) :
    (e.state.usage 3 e.host.val:Rat)≤2*exactMean F := by
  let w (x : Fin b) := (e.state.usage 3 x:Rat)
  have low := rowMass_le e.menu (fun _ => w e.host.val) w
    (fun x m => Rat.natCast_le_natCast.mpr (e.least x m))
  have part := SiteInventory.mass_subset e.nd (List.nodup_finRange _) (fun _ _ => List.mem_finRange _) w
    (fun x _ => Rat.natCast_nonneg)
  have bill := P.good_bills tr sub
  have account : rowMass (List.finRange b) w=(total e.state.usage 3:Rat) :=
    rowMass_nat _ (e.state.usage 3)
  rw [rowMass_const] at low
  rw [account] at part
  have z := Rat.mul_le_mul_of_nonneg_left e.many (Rat.natCast_nonneg (a:=e.state.usage 3 e.host.val))
  have t := Rat.mul_pos (Rat.natCast_pos.mpr A.b0) A.t0
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr A.b0)
  unfold w at low
  grind

theorem small (P : Phases A) (m : e.step∈P.all) :
    (e.move.weight:Rat)≤2*precision R*exactMean F := by
  change (e.step.increment 3:Rat)≤_
  obtain ⟨tag,i,u,um,z⟩ := P.genuine _ m
  rw [z]
  change (A.goodTips i u:Rat)≤_
  unfold Source.goodTips
  split
  · exact A.small_site i u um
  · exact Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide) A.p0) A.t0)

theorem guard (caps : A.Caps e.state.usage) (P : Phases A) (m : e.step∈P.all) :
    A.Caps e.dest.usage := by
  have allow := A.can_add _ e.host.property
  change A.Caps (updated e.state.usage e.host.val e.step.increment)
  obtain ⟨tag,i,u,um,z⟩ := P.genuine _ m
  generalize e.host.val=a at allow ⊢
  rw [z] at allow ⊢
  exact A.caps_update _ caps _ _ _ um _ allow

theorem after {L : List (Task F 1 4)} {xs : List (Fin b)}
    (P : Phases A) (sub : L⊆P.all) (m : e.step∈P.all)
    (tr : Trace A.layout .directed A.start L xs e.state)
    (old : ∀ x,(e.state.usage 3 x:Rat)≤4*exactMean F) :
    ∀ x,(e.dest.usage 3 x:Rat)≤4*exactMean F := by
  intro x
  rw [e.used,update]
  change ((e.state.usage 3 x+if x=e.host.val then e.move.weight else 0:Nat):Rat)≤_
  by_cases h : x=e.host.val
  · subst x
    rw [ite_eq_left rfl,Rat.natCast_add]
    have low := e.before P sub tr
    have fee := e.small P m
    have t := A.t0
    have bound := Rat.mul_le_mul_of_nonneg_right A.tiny_limit (Rat.le_of_lt t)
    grind
  · rw [ite_eq_right h,Nat.add_zero]
    exact old x
end Entry
end BHPT.SmallCore.Heavy
