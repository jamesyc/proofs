module
public import BHPT.SmallCoreExceptionalHeavyMountedBudget
public import BHPT.SmallCoreAssistedLargeFinish

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy ExceptionalSpread SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "bc" => (coreBudget n Paper.R)
local notation "dc" => (List.length (spreadLabels Z A))
variable {B : Z.AuxPrefixBook A.M A.pre A.peelPaid} {k : Nat} (I : Z.SpreadStart A B k)

include I

private theorem assisted_spread_zero (y : Fin N) : forestLoad B.donors.spreadChildren y=0 := by
  have small := DegreeLedger.sum_map_le B.donors.spreadChildren
    (fun r=>if r.1=y then r.2 else 0) Prod.snd (fun r _=>by split <;> omega)
  change forestLoad B.donors.spreadChildren y≤mass B.donors.spreadChildren Prod.snd at small
  rw [I.debts.spread] at small
  omega

theorem opening_without_spread
    (hi : B.donors.incidences.Perm (P.ledger.flatMap (fun r=>r.2.incidences)))
    (hs : B.donors.selectedChildren.Perm (P.ledger.flatMap (fun r=>r.2.selectedChildren)))
    (hd : B.degrees.Perm (P.ledger.flatMap (fun r=>r.2.coreDegrees)))
    (ht : B.tips.Perm (P.ledger.flatMap (fun r=>r.2.donor))) :
    TrueOpeningQuotes Z A P B.donors B.degrees B.tips k 0 := by
  have nd := (List.nodup_append.mp (active_geometry Z A.peel).1).1
  have few := (A.M.assisted_nodup nd).length_le_of_subset A.M.assisted_inside
  have cap : B.donors.Caps K p := by
    constructor
    · intro y
      have h := I.debts.incCap y
      omega
    · intro y
      have h := I.debts.selCap y
      omega
    · intro y
      rw [assisted_spread_zero Z A I]
      exact Nat.zero_le _
  refine ⟨hi,hs,hd,ht,cap,?_,I.cap,?_,?_,?_,?_⟩
  · intro y
    have h := I.forecast.load y
    have w := (I.envelope Z A B).2.2
    have b := Nat.le_trans (Nat.mul_le_mul_right (K+bc) (by decide +kernel : 48≤10^108)) w
    omega
  · exact Nat.le_trans I.forecast.mass (Nat.mul_le_mul_left _ few)
  · exact Nat.le_trans I.massCap (by rw [Nat.mul_comm A.M.assisted.length];exact Nat.mul_le_mul_left _ few)
  · exact Nat.le_trans I.debts.selected (Nat.mul_le_mul_left _ few)
  · rw [I.debts.spread];exact Nat.zero_le _

set_option maxHeartbeats 1900000 in
theorem opening_with_spread
    (S : Z.NativeSpreadProgram A) (thin : ThinProgram Z A S) (r : Z.SpreadHyp A k)
    (O : Z.ActiveSpread A S k B.tips) (active : p≤20*dc)
    (hi : ((O.meters Z A S).append B.donors).incidences.Perm (P.ledger.flatMap (fun r=>r.2.incidences)))
    (hs : ((O.meters Z A S).append B.donors).selectedChildren.Perm (P.ledger.flatMap (fun r=>r.2.selectedChildren)))
    (hd : (O.forecast Z A S++B.degrees).Perm (P.ledger.flatMap (fun r=>r.2.coreDegrees)))
    (ht : (O.tipsDue Z A S++B.tips).Perm (P.ledger.flatMap (fun r=>r.2.donor))) :
    TrueOpeningQuotes Z A P ((O.meters Z A S).append B.donors)
      (O.forecast Z A S++B.degrees) (O.tipsDue Z A S++B.tips) k dc := by
  have cap := O.joint Z A S r B.donors I.debts.incCap I.debts.selCap (assisted_spread_zero Z A I)
  have count := ActiveSpread.together Z A active
  have degree := I.before_degree Z A B S r O
  have tips := I.before_tips Z A B S O
  have tiny := Nat.le_trans (Nat.mul_le_mul_right bc (by decide +kernel : 10^20≤10^30))
    (I.envelope Z A B).2.1
  have totals := O.spread_totals Z A S thin (Nat.le_of_lt I.shape) I.scale.npos tiny
  exact ⟨hi,hs,hd,ht,cap,degree.1,tips.1,
    Nat.le_trans degree.2 (Nat.mul_le_mul_left _ count),Nat.le_trans tips.2 (Nat.mul_le_mul_left _ count),
    by
      change mass ((O.meters Z A S).selectedChildren++B.donors.selectedChildren) Prod.snd≤_
      rw [mass_append_exact]
      exact Nat.le_trans (Nat.add_le_add totals.2.1 I.debts.selected)
        (by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ count),
    by
      change mass ((O.meters Z A S).spreadChildren++B.donors.spreadChildren) Prod.snd≤_
      rw [mass_append_exact,I.debts.spread,Nat.add_zero]
      exact totals.2.2⟩
end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
