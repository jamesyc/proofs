module
public import BHPT.AtomBulkFinishPost

@[expose] public section

/-! # Signed one-row ledger, with the two-sided omission separated

All quantities here are sums over the real chamber and actual
sorted ranks. In particular a large amount of ordinary mass is not
charged a structural error or a second-copy estimate. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

variable {B : BulkBoard R v c}

namespace BulkReport
variable (T : BulkReport B i)

noncomputable def error (B : BulkBoard R v c) :=
  roleError K B.amp B.floor B.δ B.error B.ε B.μ

noncomputable def surcharge :=
  BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ + T.ticket

open scoped Classical in
noncomputable def exception (a) (x : B.Idx a) : Nat :=
  if (T.item a x).live (R.ExceptionalPrimary a) then 0 else T.width a x

open scoped Classical in
noncomputable def omitted (a) (x : B.Idx a) : Nat :=
  if (T.item a x).past (B.prior a) ∧ (T.item a x).future then 0 else T.width a x

def Positive := ∀ a∈D.atGuest i,∀ x,0≤T.weight a x

theorem surcharge0 : 0≤T.surcharge := by
  have a := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) B.bank.positive))
  have x := Rat.mul_nonneg (Rat.pow_nonneg (n:=3)
    (Rat.le_trans (by decide : (0:Rat)≤1) B.window.constant)) a
  unfold surcharge BulkDemand.publicCap
  rw [Rat.div_def,Rat.div_def]
  exact Rat.add_nonneg (Rat.mul_nonneg (Rat.add_nonneg x B.window.raw)
    (Rat.le_of_lt (Rat.inv_pos.mpr B.window.min))) T.ticket0

theorem site {a} (m : a∈D.atGuest i) (x : B.Idx a) :
    BulkDeviation (T.weight a x*((T.item a x).actual-
      T.factor*(T.item a x).offered (B.prior a) (R.ExceptionalPrimary a)))
      (error B*(T.width a x:Rat)+T.surcharge*(T.exception a x:Rat))
      (T.ticket*(T.omitted a x:Rat)) (0≤T.weight a x) := by
  classical
  by_cases z : T.width a x=0
  · have live : T.exception a x=0 := by unfold exception; simp [z]
    have miss : T.omitted a x=0 := by unfold omitted; simp [z]
    rw [z,live,miss,T.zero z,Rat.zero_mul,Rat.natCast_ofNat]
    simp only [Rat.mul_zero,Rat.zero_add]
    exact BulkDeviation.within Rat.le_refl ⟨by rw [Rat.neg_zero]; exact Rat.le_refl,Rat.le_refl⟩
  obtain ⟨p,n⟩ := T.caps a x z
  have h := (T.item a x).signed (B.prior a) B.supply B.window (B.admitted a)
    B.rate (B.space a) (R.ExceptionalPrimary a) _ _ (T.bounded a x)
  dsimp only at h
  have eq : (T.item a x).norm*(T.item a x).bound B.amp=T.ticket := by
    rw [n,BulkDemand.bound,p]; rfl
  rw [eq,T.equal a m x z] at h
  have d (x y : Rat) (n : Nat) (p : Prop) :
      (n:Rat)*(x + if p then 0 else y)=x*(n:Rat)+y*((if p then 0 else n : Nat):Rat) := by
    split <;> grind
  have e (x : Rat) (n : Nat) (p : Prop) [Decidable p] :
      (n:Rat)*(if p then 0 else x)=x*((if p then 0 else n : Nat):Rat) := by
    split <;> grind
  unfold BulkDemand.invoice BulkDemand.proximity at h
  rw [d,e] at h
  exact h

theorem exact_ledger (cost : D.Costed w N limit) :
    BulkDeviation (T.observed-T.factor*(T.goal+T.delivered))
      (error B*(B.volume i T.width:Rat)+T.surcharge*(B.volume i T.exception:Rat))
      (T.ticket*(B.volume i T.omitted:Rat)) T.Positive := by
  rw [←T.residual cost,←B.price,←B.price,←B.price,←B.add]
  exact B.deviation _ _ _ _ (fun _ m x => T.site m x)

theorem controlled (cost : D.Costed w N limit) (within : (F i).order≤N)
    (exception missed : Nat)
    (over : B.volume i T.exception ≤ exception)
    (close : B.volume i T.omitted ≤ missed) :
    BulkDeviation (T.observed-T.factor*(T.goal+T.delivered))
      (error B*((3*N:Nat):Rat)+T.surcharge*(exception:Rat))
      (T.ticket*(missed:Rat)) T.Positive :=
  (T.exact_ledger cost).weaken
    (rat_add_le
      (Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (B.volume_cap cost within T.width T.small)) B.window.err0)
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr over) T.surcharge0))
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr close) T.ticket0) id

end BulkReport
end BHPT.AtomPrep.PinMerge
