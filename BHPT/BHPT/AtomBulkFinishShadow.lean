module
public import BHPT.AtomBulkFinishDemand

@[expose] public section

/-! # A deterministic, signed, history-correct role estimate

The live score is computed on the original admitted assignments.
The comparison score is unconditional except for one centered
observable of the primary. No future secondary host appears in that
observable. The two-sided and one-sided inequalities are simultaneous.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern
variable {v g c r K D b : Nat} {S : AtomTemplate v g}
    {P : BulkPaint v g c} {I : BulkInk c} {p ρ α δ e ε μ : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {H : List (HubPlacement v g)}
    {A : PublicBulk P K D b r α ρ}
    {L : BulkLocal S P I (rosterHome H) r p ρ} {F : SparsePalette v g}

namespace BulkDemand
variable (T : BulkDemand L (F.ground H r) st σ) (prior : Trace v)

def live (exceptional : Prop) := ¬exceptional ∧ T.regular

def past : Prop := priorFar (rosterHome H) r prior (pins T.shape)

def future : Prop := (F.ground H r).later L.root (pins T.shape)

open scoped Classical in
noncomputable def increment (exceptional : Prop) (u : Fin v) : Rat :=
  if T.live exceptional ∧ 0<S.fixed ∧ T.past prior then T.source u-T.target else 0

noncomputable def offered (exceptional : Prop) :=
  T.target+T.increment prior exceptional (L.root.start L.trials.order_pos)

def publicCap (K : Nat) (α ρ δ e μ : Rat) :=
  (α^3/(ρ^36)+rowError K α ρ δ e)/μ

variable (U : InkSupply P I (F.ground H r) ρ)
    (W : BulkWindow A st σ δ e ε μ) (m : A.Active st σ (L.book false))
    (cost : (v:Rat)*p≤α)
    (space : L.ground=(F.withEarlier H r prior).ground H r)

include space m in
theorem admission :
    A.admits (L.book false) (pins T.shape)=true ↔
      (F.ground H r).common S.guest (pins T.shape) ∧ T.past prior ∧
      (F.ground H r).front L.root (pins T.shape) ∧ T.future := by
  rw [PublicBulk.active_mask m,(L.fence false).mask,space]
  exact F.earlier_split H r prior _ L.root

include U cost in
theorem offered_bound (small : ρ≤1) (exceptional : Prop) :
    0≤T.offered prior exceptional ∧ T.offered prior exceptional≤T.bound α := by
  classical
  unfold offered increment
  split
  · rw [show ∀ x y : Rat,x+(y-x)=y by intros; grind]
    exact T.source_bound U cost small _
  rw [Rat.add_zero]
  exact T.target_bound cost small

include U cost in
theorem displayed_bound (small : ρ≤1) (exceptional : Prop) :
    0≤T.multiplier*T.offered prior exceptional ∧
      T.multiplier*T.offered prior exceptional≤T.norm*T.bound α := by
  have z := T.offered_bound prior U cost small exceptional
  exact ⟨Rat.mul_nonneg T.multiplier_price.1 z.1,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right T.multiplier_price.2 z.1)
      (Rat.mul_le_mul_of_nonneg_left z.2 T.norm0)⟩

theorem exact_price (ex : Prop) (reg : T.live ex)
    (common : (F.ground H r).common S.guest (pins T.shape)) (early : T.past prior)
    (front : (F.ground H r).front L.root (pins T.shape)) :
    T.multiplier*T.offered prior ex=
    (v:Rat)^(pins T.shape).length*
       ((L.book false).toll st σ T.shape * price (L.root.actualSteps L.trials) T.shape) := by
  classical
  rw [T.factors reg.2,L.first_charge,multiplier,ite_eq_left common]
  unfold offered increment
  by_cases a : 0<S.fixed
  · rw [ite_eq_left (And.intro reg ⟨a,early⟩),show ∀ x y : Rat,x+(y-x)=y by intros;grind,
      source,RootedBulk.actualSteps,RootedBulk.start,dite_eq_left a,ite_eq_left (front a),
      fuel,unitPrice]
    grind
  · rw [ite_eq_right (fun h => a h.2.1),Rat.add_zero,dite_eq_right a,
      target,unitAverage_bare L.root L.trials T.shape a (L.root.start L.trials.order_pos),
      unitPrice,RootedBulk.actualSteps]
    grind

theorem gate_zero (ex : Prop) (reg : T.live ex)
    (early : T.past prior)
    (lost : ¬((F.ground H r).common S.guest (pins T.shape) ∧
      (F.ground H r).front L.root (pins T.shape))) :
    T.multiplier*T.offered prior ex=0 := by
  classical
  by_cases c : (F.ground H r).common S.guest (pins T.shape)
  · have no : ¬ (F.ground H r).front L.root (pins T.shape) := fun p => lost ⟨c,p⟩
    have a : 0<S.fixed := Classical.byContradiction (fun u => no (fun h => False.elim (u h)))
    have bad : ¬(F.ground H r).clear (pins T.shape) (S.anchor (L.root.primaryIndex a)) :=
      fun u => no (fun _ => u)
    rw [offered,increment,ite_eq_left (And.intro reg ⟨a,early⟩),
      show ∀ x y : Rat,x+(y-x)=y by intros;grind,
      source,RootedBulk.start,dite_eq_left a,ite_eq_right bad,Rat.mul_zero]
  rw [multiplier,ite_eq_right c,Rat.zero_mul]

open scoped Classical in
noncomputable def invoice (err high : Rat) (exceptional : Prop) :=
  err + if T.live exceptional then 0 else high

open scoped Classical in
noncomputable def proximity (X : Rat) :=
  if T.past prior ∧ T.future then 0 else X

include W U cost m space in
theorem signed (ex : Prop) (q width : Rat) (limit : Box q width) :
    let Y := T.norm*T.bound α
    let X := publicCap K α ρ δ e μ + Y
    BulkDeviation (q*(T.actual-T.multiplier*T.offered prior ex))
      (width*T.invoice (roleError K α ρ δ e ε μ) X ex)
      (width*T.proximity prior Y) (0≤q) := by
  classical
  intro Y X
  have lab := T.displayed_bound prior U cost A.probability ex
  have norm : 0≤Y := Rat.le_trans lab.1 lab.2
  have positive : 0≤width := by have a := limit.1;have b := limit.2;grind
  have small := W.err0
  have pr : 0≤T.proximity prior Y := by unfold proximity; split <;> grind
  have total := Rat.mul_nonneg positive pr
  unfold invoice
  by_cases legal : T.live ex
  · rw [ite_eq_left legal,Rat.add_zero]
    cases gate : A.admits (L.book false) (pins T.shape) with
    | true =>
      obtain ⟨c,early,f,_⟩ := (T.admission prior m space).mp gate
      have r := W.gate m (L.rule false cost) T.shape T.size T.few
      dsimp only at r
      rw [ite_eq_left gate] at r
      rw [T.exact_price prior ex legal c early f]
      exact BulkDeviation.within total (limit.mul r)
    | false =>
      rw [actual,W.blocked m T.shape T.size gate,Rat.mul_zero]
      by_cases ok : T.past prior ∧ T.future
      · have gone : ¬((F.ground H r).common S.guest (pins T.shape) ∧
            (F.ground H r).front L.root (pins T.shape)) := by
          intro a
          exact Bool.false_ne_true (gate.symm.trans ((T.admission prior m space).mpr
            ⟨a.1,ok.1,a.2,ok.2⟩))
        rw [T.gate_zero prior ex legal ok.1 gone,show (0:Rat)-0=0 by grind,Rat.mul_zero]
        have h := Rat.mul_nonneg positive small
        exact BulkDeviation.within total ⟨by grind,h⟩
      rw [proximity,ite_eq_right ok]
      exact (BulkDeviation.omission limit lab.1 lab.2).weaken
        (Rat.mul_nonneg positive small) Rat.le_refl id
  rw [ite_eq_right legal]
  have u : Box T.actual (publicCap K α ρ δ e μ) :=
    W.absolute m (L.rule false cost) T.shape T.size T.few
  have l : Box (-(T.multiplier*T.offered prior ex)) Y := by
    constructor <;> change _≤_ <;> unfold Y <;> obtain ⟨_,_⟩ := lab <;> grind
  have v := u.add l
  rw [←Rat.sub_eq_add_neg] at v
  exact BulkDeviation.within total
    ((limit.mul v).weaken (Rat.mul_le_mul_of_nonneg_left (show X≤_ by grind) positive))

end BulkDemand
end BHPT.AtomPrep.PinMerge
