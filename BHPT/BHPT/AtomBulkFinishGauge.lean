module
public import BHPT.AtomBulkFinishPressure
public import BHPT.AtomBulkFinishTicket

@[expose] public section

/-! # Products with deterministic port normalization

These terms are used both on the guest axis of a fixed slot/edge
and on the host axis of a fixed pin. They share the same painted
status as the ordinary tuple table. Nothing is resampled here.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat}

namespace BulkGauge
variable (P : BulkPaint v g c) (X : List (BulkColor v g c))

def wires := X.map (fun a => BulkWire.color a.1 a.2)
def gain := (X.map (fun a => (P.density a)⁻¹)).prod

noncomputable def active (st : BulkStatus v g) (σ : BulkTape v g c) :=
  (X.map fun a => rawFactor P st σ a.1 a.2).prod

def valid := ∀ a∈X,0<P.density a

def seen (j : Name v g) :=
  ∀ w∈wires X,j=w.pair.1 ∨ j=w.pair.2

def clean (home : Fin g→Fin v→Prop) (r : Nat) :=
  (wires X).Pairwise (BulkWire.Separated home r)

theorem length : (wires X).length=X.length := List.length_map _

theorem cost : ((wires X).map (BulkWire.allow P)).prod=1 := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    change (BulkWire.allow P (.color a.1 a.2))*((wires X).map (BulkWire.allow P)).prod=1
    rw [ih,Rat.mul_one]
    rfl

theorem exact_mean (ok : valid P X) :
    gain P X * ((wires X).map (BulkWire.prediction P)).prod=1 := by
  induction X with
  | nil => exact Rat.mul_one _
  | cons a X ih =>
    let q := ((wires X).map (BulkWire.prediction P)).prod
    have b : gain P X*q=1 := ih (fun z m => ok _ (List.mem_cons_of_mem a m))
    have n := Rat.inv_mul_cancel _ (Rat.ne_of_gt (ok a List.mem_cons_self))
    change ((P.density a)⁻¹*gain P X)*(P.density a*q)=1
    rw [show (P.density a)⁻¹*gain P X*(P.density a*q)=
        (P.density a)⁻¹*P.density a*(gain P X*q) by grind,n,b,Rat.one_mul]

variable (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)

noncomputable def state : BulkStatus v g :=
  fun u => P.bank.portState P.rounds d k u ω

theorem exact_live (σ : BulkTape v g c) :
    gain P X * productValue ((wires X).map (BulkWire.late P d k ω)) σ=
    active P X (state P d k ω) σ := by
  induction X with
  | nil => exact Rat.mul_one _
  | cons a X ih =>
    let b := BulkSlice.BulkPaintRead (state P d k ω) σ P a
    let q := productValue ((wires X).map (BulkWire.late P d k ω)) σ
    change ((P.density a)⁻¹*gain P X)*(b*q)=b/(P.density a)*active P X (state P d k ω) σ
    rw [←ih,Rat.div_def]
    change ((P.density a)⁻¹*gain P X)*(b*q)=b*(P.density a)⁻¹*(gain P X*q)
    grind

theorem norm {R : Rat} (floor : ∀ a∈X,Box (P.density a)⁻¹ R) :
    Box (gain P X) (R^X.length) := by
  induction X with
  | nil =>
    change Box 1 (R^0)
    rw [Rat.pow_zero]
    exact ⟨by decide,Rat.le_refl⟩
  | cons a X ih =>
    have h := (floor a List.mem_cons_self).mul (ih (fun b m => floor b (List.mem_cons_of_mem a m)))
    rw [List.length_cons,Rat.pow_succ,Rat.mul_comm]
    exact h

/-- Two literal addresses may have a shared varying endpoint.
Only the two fixed ends need to be separated. -/
theorem fork {H : Fin g→Fin v→Prop} {r : Nat} {a b j : Name v g}
    {u w : BulkWire v g c} (first : u.pair=(a,j) ∨ u.pair=(j,a))
    (second : w.pair=(b,j) ∨ w.pair=(j,b))
    (far : ¬Within (hubIncidence H) (r+r) a b) :
    BulkWire.Separated H r u w := by
  intro n
  apply far
  unfold PairWithin at n
  rcases first with e|e <;> rcases second with f|f <;> rw [e,f] at n <;>
    rcases n with ⟨p,q⟩|⟨p,q⟩
  all_goals first
    | exact radius_widen (Nat.le_add_right _ _) p
    | exact radius_widen (Nat.le_add_right _ _) q
    | exact radius_join p q
    | exact radius_join q p

theorem slot (i : Fin g) (y : Fin v) (a : Fin c) :
    (BulkWire.color (guestSlotPort i y) a).pair=(.inr i,.inl y) := by
  change atomPair (literalPort (guestSlotPort i y))=_
  rw [guest_slot_literal]
  rfl

theorem edge (y z : Fin v) (ne : y≠z) (a : Fin c) :
    let w : BulkWire v g c := .color (physicalPort (Edge.ofDistinct y z ne)) a
    w.pair=(.inl z,.inl y) ∨ w.pair=(.inl y,.inl z) := by
  intro w
  change atomPair (literalPort (physicalPort (Edge.ofDistinct y z ne)))=_ ∨
    atomPair (literalPort (physicalPort (Edge.ofDistinct y z ne)))=_
  rw [physical_port_literal]
  unfold Edge.ofDistinct
  split
  · exact .inr rfl
  · exact .inl rfl

end BulkGauge

/-- The exact single-column receipt in the joint theorem. -/
def BulkColumn.Read (C : BulkColumn v g c)
    (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c) (δ e : Rat) : Prop :=
  Box (scoreOf (C.late P d k ω) σ-C.Estimate P) (3*δ+C.cost P*e)

end BHPT.AtomPrep.PinMerge
