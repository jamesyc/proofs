module
public import BHPT.SmallCorePeeledMarch

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

private theorem enough_large_bank {w e v : Nat} (pos : 0<v) (room : 10000*(e+v)≤w) :
    10000≤w := by omega

/-- After all selected dates, use the one-quarter degree threshold on
the same physical W; no donor palette is replaced or enlarged. -/
def peel_large_rates (b k τ : Nat) (τ0 : 0<τ) (v0 : 0<width n R) (bv : b≤width n R)
    (room : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length) : Z.PeelRates :=
  let W := Z.restLabels.length
  let hz : 10000≤W := enough_large_bank v0 room
  ⟨b,k,W/4,τ,W/100,W/100,by omega,τ0,by omega⟩

/-- The completed line has paid the original W degree, not a
newly sampled law. The quarter-height meter can start immediately. -/
theorem peel_large_degree {w b v e : Nat} (bv : b≤v) (v0 : 0<v)
    (room : 10000*(e+v)≤w) :
    w/5+5*b≤w/4+(b+1) := by
  have H := enough_large_bank v0 room
  omega

private theorem measured_degree_total {w v e b u t old : Nat} (v0 : 0<v) (bv : b≤v)
    (room : 10000*(e+v)≤w) (parts : u+t≤e) (known : old≤w*v+2*u*(b+1)) :
    old+t*(2*(b+1))≤(w/4)*(w/100) := by
  have H := enough_large_bank v0 room
  have bW : b+1≤w := by omega
  calc
    _ ≤ w*v+(u+t)*(2*(b+1)) := by
      rw [Nat.add_mul]
      have B : 2*u*(b+1)=u*(2*(b+1)) := by ac_rfl
      omega
    _ ≤ w*v+e*(2*w) := Nat.add_le_add_left
      (Nat.mul_le_mul parts (Nat.mul_le_mul_left _ bW)) _
    _ = w*(v+2*e) := by rw [Nat.mul_add]; congr 1;ac_rfl
    _ ≤ (8*(w/4))*(v+2*e) := Nat.mul_le_mul_right _ (by omega)
    _ = (w/4)*(8*(v+2*e)) := by ac_rfl
    _ ≤ (w/4)*(w/100) := Nat.mul_le_mul_left _ (by omega)

private theorem measured_leaf_total {τ k w u t e old : Nat} (parts : u+t≤e)
    (known : old≤u*k) (capacity : e*k≤τ*(w/100)) :
    old+t*k≤τ*(w/100) := by
  calc
    _ ≤ (u+t)*k := by rw [Nat.add_mul];omega
    _ ≤ e*k := Nat.mul_le_mul_right k parts
    _ ≤ _ := capacity

/-- Start the peeled march on the actual dated run. Both total bills
include every still unprocessed peeled guest. The current degree may
be supplied directly under the quarter-height cap. -/
theorem peel_large_meter_from_threshold {E : List (Edge (m+1+p))}
    {todo : List (Fin (m+1+p))} {bill : List (Fin (m+1+p)×Nat)} (b k τ u : Nat)
    (τ0 : 0<τ) (v0 : 0<width n R) (bv : b≤width n R)
    (room : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (available : ∀ x∈todo,∀ y∈Z.restLabels,(debitForest Z.hostGraph (Z.internalDebits++E)).Adj x y)
    (degree : ∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++E) Z.restLabels y).length≤
      Z.restLabels.length/4+(b+1))
    (load : ∀ y,forestLoad bill y≤τ+k/2)
    (parts : u+todo.length≤Z.exceptionActive.length)
    (contact : mass (Z.internalDebits++E) (qCost Z.restLabels)≤Z.restLabels.length*width n R+2*u*(b+1))
    (leaves : mass bill Prod.snd≤u*k)
    (capacity : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100)) :
    Nonempty (Z.PeelMeter (Z.peel_large_rates b k τ τ0 v0 bv room) todo E bill) :=
  ⟨⟨run,available,degree,load,measured_degree_total v0 bv room parts contact,
    measured_leaf_total parts leaves capacity⟩⟩

/-- The stronger source invoice W/5+5b fits the same actual quarter
threshold; no choice in the proof changes the old run or its ledger. -/
theorem peel_large_meter {E : List (Edge (m+1+p))}
    {todo : List (Fin (m+1+p))} {bill : List (Fin (m+1+p)×Nat)} (b k τ u : Nat)
    (τ0 : 0<τ) (v0 : 0<width n R) (bv : b≤width n R)
    (room : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (available : ∀ x∈todo,∀ y∈Z.restLabels,(debitForest Z.hostGraph (Z.internalDebits++E)).Adj x y)
    (degree : ∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++E) Z.restLabels y).length≤
      Z.restLabels.length/5+5*b)
    (load : ∀ y,forestLoad bill y≤τ+k/2)
    (parts : u+todo.length≤Z.exceptionActive.length)
    (contact : mass (Z.internalDebits++E) (qCost Z.restLabels)≤Z.restLabels.length*width n R+2*u*(b+1))
    (leaves : mass bill Prod.snd≤u*k)
    (capacity : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100)) :
    Nonempty (Z.PeelMeter (Z.peel_large_rates b k τ τ0 v0 bv room) todo E bill) :=
  Z.peel_large_meter_from_threshold b k τ u τ0 v0 bv room run available
    (fun y yw=>Nat.le_trans (degree y yw) (peel_large_degree bv v0 room))
    load parts contact leaves capacity

end BHPT.SmallCore.Regular.Layout
