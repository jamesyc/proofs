module
public import BHPT.TerminalTailColumn
public import BHPT.AtomBulkFinishGauge

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c m : Nat}

/-- A finite signed sum against two paint addresses sharing one
varying coordinate. The original coefficients and endpoint roles
are fixed before either paint step. -/
structure SignedFork (v g c m : Nat) where
  key : Fin m→Name v g
  inj : ∀ i j,key i=key j→i=j
  ports : Fin m→List (BulkColor v g c)
  width : ∀ i,(ports i).length≤2
  seen : ∀ i,BulkGauge.seen (ports i) (key i)
  weight : Fin m→Rat

namespace SignedFork
variable (Q : SignedFork v g c m) (P : BulkPaint v g c)
    (C : Rat) (C0 : 0≤C)
    (bounded : ∀ i,Box (Q.weight i*BulkGauge.gain P (Q.ports i)) C)

noncomputable def column : BulkColumn v g c where
  count := m
  arity := 2
  key := Q.key
  coverage := by
    intro L nd Y hit
    have bound := injective_image_le L Y Q.key nd (fun _ _ h=>Q.inj _ _ h) hit
    omega
  wires i := BulkGauge.wires (Q.ports i)
  width i := by rw [BulkGauge.length]; exact Q.width i
  reads := Q.seen
  coeff i := Q.weight i*BulkGauge.gain P (Q.ports i)
  cap := C
  cap0 := C0
  small := bounded

theorem calibrated (M : Nat) (host : (v:Rat)*C≤(M:Rat)) (count : (m:Rat)*C≤(M:Rat)) :
    (Q.column P C C0 bounded).Calibrated M :=
  ⟨show 0<2 from by decide,host,count⟩

theorem far (home : Fin g→Fin v→Prop) (r : Nat)
    (H : ∀ i,BulkGauge.clean (Q.ports i) home r) :
    (Q.column P C C0 bounded).Far home r := H

theorem estimate (H : ∀ i,BulkGauge.valid P (Q.ports i)) :
    (Q.column P C C0 bounded).Estimate P=((List.finRange m).map Q.weight).sum := by
  unfold BulkColumn.Estimate
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change Q.weight i*BulkGauge.gain P (Q.ports i)*
    ((BulkGauge.wires (Q.ports i)).map (BulkWire.prediction P)).prod=_
  rw [Rat.mul_assoc,BulkGauge.exact_mean P _ (H i),Rat.mul_one]

theorem score (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) :
    scoreOf ((Q.column P C C0 bounded).late P d k ω) σ =
      ((List.finRange m).map fun i => Q.weight i*
        BulkGauge.active P (Q.ports i) (BulkGauge.state P d k ω) σ).sum := by
  rw [BulkColumn.late,BulkColumn.score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change Q.weight i*BulkGauge.gain P (Q.ports i)*
    productValue ((BulkGauge.wires (Q.ports i)).map (BulkWire.late P d k ω)) σ=_
  rw [Rat.mul_assoc,BulkGauge.exact_live]

/-- Exact same-tape two-paint comparison, not a conditional product
of marginals after any anchor locations have been chosen. -/
theorem compared (H : ∀ i,BulkGauge.valid P (Q.ports i))
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) {δ e : Rat}
    (read : (Q.column P C C0 bounded).Read P d k ω σ δ e) :
    Box (((List.finRange m).map fun i => Q.weight i*
      (BulkGauge.active P (Q.ports i) (BulkGauge.state P d k ω) σ-1)).sum)
      (3*δ+(Q.column P C C0 bounded).cost P*e) := by
  have h := read
  unfold BulkColumn.Read at h
  rw [Q.score P C C0 bounded,Q.estimate P C C0 bounded H,←rat_sum_map_sub] at h
  have eq : (fun i => Q.weight i*BulkGauge.active P (Q.ports i) (BulkGauge.state P d k ω) σ-Q.weight i)=
      (fun i=>Q.weight i*(BulkGauge.active P (Q.ports i) (BulkGauge.state P d k ω) σ-1)) := by
    funext i
    grind
  rwa [eq] at h

end SignedFork
end BHPT.AtomPrep.PinMerge
