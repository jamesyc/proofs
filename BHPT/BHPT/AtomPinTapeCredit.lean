module
public import BHPT.AtomPinJointSet
public import BHPT.AtomBulkFinishPressure

@[expose] public section

/-! Patch the common three real tapes into true hub-injection
moments. In particular, the upper pressure bound is applied to
the actual matching denominator, not a hypothetical live row. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}

noncomputable def FrozenHubCopies.SourceWeights.rowMass (w : FrozenHubCopies.SourceWeights H)
    (h : HubPlacement v g) : Rat := by
  classical
  exact if m : h∈H then (Series (w ⟨h,m⟩):Rat) else 0

theorem FrozenHubCopies.SourceWeights.row_mass (w : FrozenHubCopies.SourceWeights H)
    (h : {h // h∈H}) : w.rowMass h.val=(Series (w h):Rat) := by
  simp [FrozenHubCopies.SourceWeights.rowMass,h.property]

theorem FrozenHubCopies.SourceWeights.row_mass_nonneg (w : FrozenHubCopies.SourceWeights H)
    (h : HubPlacement v g) (m : h∈H) : 0≤w.rowMass h :=
  (w.row_mass ⟨h,m⟩).symm ▸ Rat.natCast_nonneg

namespace BulkHubOffer
variable (A : BulkHubOffer P H)

noncomputable def frozen (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω) :
    FrozenHubCopies H A.mask :=
  ⟨A.unique,P.bank,A.named,A.lines,P.rounds,d,k,ω,quota⟩

noncomputable def weightColumn (w : FrozenHubCopies.SourceWeights H)
    (Q : Nat) (floor : ∀ h∈H,v≤Q*h.pins)
    (L : Rat) (L0 : 0≤L) (bound : ∀ h∈H,Box (w.rowMass h) (L*(v:Rat))) :
    BulkHubPrice H :=
  BulkHubPrice.ofTotal H A.active Q floor w.rowMass L L0 bound

theorem weighted_column_eq (w : FrozenHubCopies.SourceWeights H)
    (Q : Nat) (floor : ∀ h∈H,v≤Q*h.pins)
    (L : Rat) (L0 : 0≤L) (bound : ∀ h∈H,Box (w.rowMass h) (L*(v:Rat))) :
    (A.weightColumn w Q floor L L0 bound).weight=w.rowMass := rfl

theorem drift_is_column (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (w : FrozenHubCopies.SourceWeights H) (y : Fin v) :
    (A.frozen d k ω quota).fixedDrift w y=
      (H.map fun h => w.rowMass h * indicator ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
        decide ((P.bank.fiberName (rosterHome H) A.named P.rounds k j).tip=y)) *
        ((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)⁻¹).sum := by
  rw [FrozenHubCopies.fixed_drift_indicator]
  let f (h : HubPlacement v g) := w.rowMass h * indicator
    ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
      decide ((P.bank.fiberName (rosterHome H) A.named P.rounds k j).tip=y)) *
    ((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)⁻¹
  change (H.attach.map _).sum=(H.map f).sum
  rw [←List.attach_map_val (f:=f) (l:=H)]
  congr 1
  apply List.map_congr_left
  intro h _
  change (Series (w h):Rat)*indicator (_)*_ = f h.val
  unfold f
  rw [w.row_mass h]
  rfl

theorem drift_from_actual_tape (w : FrozenHubCopies.SourceWeights H)
    (Q : Nat) (floor : ∀ h∈H,v≤Q*h.pins)
    (L : Rat) (L0 : 0≤L) (bound : ∀ h∈H,Box (w.rowMass h) (L*(v:Rat)))
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D) (tag : Fin c) (y : Fin v)
    (p : Rat) (keep : P.keepRate=fun _ => p) (p0 : 0≤p) (p1 : p≤1)
    (δ e : Rat) (e0 : 0≤e)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (receipt : let C := (A.weightColumn w Q floor L L0 bound).column A.order A.unique D degree tag y
      Box (scoreOf (C.late P d k ω) σ-C.Estimate P) (3*δ+C.cost P*e)) :
    (A.frozen d k ω quota).fixedDrift w y≤
      (v:Rat)*(3*δ)+(1+e)*(A.price*(H.map w.rowMass).sum) := by
  rw [A.drift_is_column d k ω quota]
  exact (A.weightColumn w Q floor L L0 bound).pressure A D degree tag y w.row_mass_nonneg
    p keep p0 p1 δ e e0 d k ω σ quota receipt

/-- One real paid pin allocation for all fixed-host source tests
certified by one shared set of protection/merge/color tapes. -/
theorem choose_from_actual_tape {β : Type} (T : List β) (w : β→FrozenHubCopies.SourceWeights H)
    (y : β→Fin v) (cap : β→Nat) (tag : Fin c)
    (Q : Nat) (floor : ∀ h∈H,v≤Q*h.pins)
    (L : Rat) (L0 : 0≤L) (bound : ∀ t,∀ h∈H,Box ((w t).rowMass h) (L*(v:Rat)))
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (p : Rat) (keep : P.keepRate=fun _ => p) (p0 : 0≤p) (p1 : p≤1)
    (δ e : Rat) (e0 : 0≤e)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (receipt : ∀ t∈T,let C :=
      (A.weightColumn (w t) Q floor L L0 (bound t)).column A.order A.unique D degree tag (y t)
      Box (scoreOf (C.late P d k ω) σ-C.Estimate P) (3*δ+C.cost P*e))
    (s : Rat) (s0 : 0≤s) (budget low bits : Nat) (few : T.length<2^bits)
    (a : β→(h : {h // h∈H})→Nat)
    (width : ∀ t∈T,∀ h,(a t h:Rat)*s≤1/2) (limits : ∀ t∈T,∀ h j,w t h j≤a t h)
    (mass : ∀ t∈T,4*s*((v:Rat)*(3*δ)+(1+e)*(A.price*(H.map (w t).rowMass).sum))+1≤(budget:Rat))
    (rise : 1≤(low:Rat)*s) (safe : ∀ t∈T,low*(budget+bits)≤cap t) :
    let B := A.frozen d k ω quota
    ∃ used,∃ alloc : PinSample.Joint B.stock used,
      (∀ t∈T,PinSample.fibreSum ((B.fixedScores (w t) (y t)).map Prod.snd) used<cap t) ∧
      (∀ h j,∃ c∈nativeHubSelectedCopies P.bank P.rounds d k ω h.val,
        (B.allocation alloc).assigned h j=B.copyName c) := by
  intro B
  apply B.choose_fixed_credits T w y cap s s0 budget low bits few a width limits _ rise safe
  intro t ht
  have leg := A.drift_from_actual_tape (w t) Q floor L L0 (bound t) D degree tag (y t)
    p keep p0 p1 δ e e0 d k ω σ quota (receipt t ht)
  exact Rat.le_trans (rat_add_le (Rat.mul_le_mul_of_nonneg_left leg
    (Rat.mul_nonneg (by decide : (0:Rat)≤4) s0)) Rat.le_refl) (mass t ht)

end BulkHubOffer
end BHPT.AtomPrep.PinMerge
