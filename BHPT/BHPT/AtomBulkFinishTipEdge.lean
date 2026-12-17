module
public import BHPT.AtomBulkFinishTipBudget
public import BHPT.AtomBulkFinishMenu

@[expose] public section

/-! # Pin row for (D) and for a direct predecessor in (F)

The optional extra wire is the very same physical port and color
as in the ordinary row. An inactive or diagonal hit contributes zero,
never a fictitious positive-rate request. The two fixed ends must be
far; the shared varying endpoint need not be independent of itself.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat} {P : BulkPaint v g c} {h : HubPlacement v g}

theorem bulk_inverse_le {ρ x : Rat} (pos : 0<ρ) (u : ρ≤x) :
    Box x⁻¹ ρ⁻¹ := by
  have z : 0<x := by grind
  have r := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (Rat.inv_pos.mpr z))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt z)] at r
  have b := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have a := Rat.mul_le_mul_of_nonneg_left r b
  rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),Rat.one_mul,Rat.mul_one] at a
  exact ⟨by have p := Rat.inv_pos.mpr z; grind,a⟩

structure BulkLink (P : BulkPaint v g c) where
  target : Fin v
  ink : Fin c
  ban : List (Fin v)
  loop : target∈ban
  floor : Rat
  floor0 : 0<floor
  floor1 : floor≤1
  supply : ∀ u,u∉ban→∀ d : target≠u,
    floor≤P.density (physicalPort (Edge.ofDistinct target u d),ink)

namespace BulkLink

variable (L : BulkLink P)

theorem apart {u : Fin v} (m : u∉L.ban) : L.target≠u := fun eq => m (eq ▸ L.loop)

def mark (u : Fin v) (m : u∉L.ban) : BulkColor v g c :=
  (physicalPort (Edge.ofDistinct L.target u (L.apart m)),L.ink)

def layer (first : Bool) (u : Fin v) : List (BulkColor v g c) :=
  if m : u∉L.ban then if first then [L.mark u m] else [] else []

theorem clean (first : Bool) (u : Fin v) : BulkGauge.valid P (L.layer first u) := by
  intro q use
  unfold layer at use
  split at use
  next m =>
    split at use
    · rw [List.mem_singleton] at use
      subst q
      have a : L.floor≤P.density (L.mark u m) := L.supply u m (L.apart m)
      exact by have z := L.floor0; grind
    · contradiction
  next => contradiction

theorem probe (first : Bool) (u : Fin v) {a : BulkWire v g c}
    (m : a∈BulkGauge.wires (L.layer first u)) :
    a.pair=(.inl L.target,.inl u) ∨ a.pair=(.inl u,.inl L.target) := by
  unfold layer at m
  split at m
  next good =>
    split at m
    · rw [BulkGauge.wires,List.map_singleton,List.mem_singleton] at m
      subst a
      exact (BulkGauge.edge L.target u (L.apart good) L.ink).symm
    · contradiction
  next => contradiction

theorem gain (first : Bool) (u : Fin v) :
    Box (BulkGauge.gain P (L.layer first u)) L.floor⁻¹ := by
  have b : Box 1 L.floor⁻¹ := by
    have k := bulk_inverse_le L.floor0 L.floor1
    rwa [show (1:Rat)⁻¹=1 by simpa only [Rat.one_mul] using Rat.mul_inv_cancel 1 (by decide)] at k
  unfold layer
  split
  next m =>
    split
    · unfold BulkGauge.gain
      rw [List.map_singleton,List.prod_cons,List.prod_nil,Rat.mul_one]
      exact bulk_inverse_le L.floor0 (L.supply u m (L.apart m))
    · exact b
  next => exact b

theorem cheap (C : Rat) (c0 : 0≤C) : C≤C*L.floor⁻¹ := by
  have b := (bulk_inverse_le L.floor0 L.floor1).2
  rw [show (1:Rat)⁻¹=1 by simpa only [Rat.one_mul] using Rat.mul_inv_cancel 1 (by decide)] at b
  have q := Rat.mul_le_mul_of_nonneg_left b c0
  rw [Rat.mul_one] at q
  exact q

def cut (f : Fin v→Rat) (u : Fin v) : Rat := if u∉L.ban then f u else 0

theorem cut_bound (f : Fin v→Rat) (C : Rat) (c0 : 0≤C)
    (bound : ∀ u,Box (f u) C) (u : Fin v) : Box (L.cut f u) C := by
  unfold cut
  split
  · exact bound u
  · exact ⟨by grind,c0⟩

def test (h : HubPlacement v g) (first : Bool) (f : Fin v→Rat) (C : Rat) (c0 : 0≤C)
    (bound : ∀ u,Box (f u) C) : BulkTip P h where
  layer := L.layer first
  tag := L.ink
  arity := 2
  length := by
    intro u
    unfold layer
    split
    · split <;> simp
    · simp
  reads := by
    intro u a m
    rcases L.probe first u m with eq|eq
    · exact .inr (by rw [eq])
    · exact .inl (by rw [eq])
  valid := L.clean first
  weight := L.cut f
  cap := C*L.floor⁻¹
  cap0 := Rat.mul_nonneg c0 (Rat.le_of_lt (Rat.inv_pos.mpr L.floor0))
  base := fun u => (L.cut_bound f C c0 bound u).weaken (L.cheap C c0)
  fee := fun u => (L.cut_bound f C c0 bound u).mul (L.gain first u)

variable (first : Bool) (f : Fin v→Rat) (C : Rat) (c0 : 0≤C) (bound : ∀ u,Box (f u) C)

theorem separated (h : HubPlacement v g) {home : Fin g→Fin v→Prop} {r : Nat}
    (far : ¬Within (hubIncidence home) (r+r) (.inr h.guest) (.inl L.target)) :
    (L.test h first f C c0 bound).Apart home r := by
  intro u
  refine ⟨?_,fun a m => BulkGauge.fork (.inl (BulkWinner.pair ..)) (L.probe first u m) far⟩
  change BulkGauge.clean (L.layer first u) home r
  unfold layer
  split
  next => split <;> simp [BulkGauge.clean,BulkGauge.wires]
  next => simp [BulkGauge.clean,BulkGauge.wires]

/-- A queried edge is oriented from the fixed target to the running
host, exactly as in `BulkMenu.primaryFactor`. -/
noncomputable def multiplier (st : BulkStatus v g) (σ : BulkTape v g c)
    (first : Bool) (u : Fin v) : Rat := if first then
    edgeFactor P st σ L.ink L.target u else 1

theorem conversion (st : BulkStatus v g) (σ : BulkTape v g c) (u : Fin v) :
    L.cut f u * BulkGauge.active P (L.layer first u) st σ=
    L.cut f u * L.multiplier st σ first u := by
  by_cases m : u∉L.ban
  · cases first with
    | false =>
      simp only [layer,dite_eq_left m,Bool.false_eq_true,ite_false,multiplier]
      rfl
    | true =>
      simp only [layer,dite_eq_left m,ite_true,multiplier,edgeFactor_of_ne P st σ L.ink L.target u
        (L.apart m),BulkGauge.active,List.map_singleton,List.prod_cons,List.prod_nil,Rat.mul_one,mark]
  · simp [cut,m]

theorem exact_draw {H : List (HubPlacement v g)} (A : BulkHubOffer P H)
    (h : HubPlacement v g) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c) :
    (L.test h first f C c0 bound).realized d k ω σ =
    anchorSum fun y => (L.cut f y * L.multiplier (BulkGauge.state P d k ω) σ first y) *
      indicator ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
        decide ((P.bank.fiberName (rosterHome H) A.named P.rounds k j).tip=y)) := by
  unfold BulkTip.realized anchorSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  rw [←BulkWinner.at_tip P d k ω (rosterHome H) A.named,←L.conversion first f]
  change L.cut f y * _ * BulkGauge.active P (L.layer first y) _ _=_
  grind

end BulkLink
end BHPT.AtomPrep.PinMerge
