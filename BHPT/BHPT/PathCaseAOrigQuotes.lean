module
public import BHPT.PathCaseAAnchorSnapshot
public import BHPT.PathCaseAOrigDrift
public import BHPT.PhysicalThreeRows

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor AtomDecomposition BulkSnapshot FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    (G : BulkBoard R v c) (P : NativeAnchorPaint v g c) {s C a δ e : Rat}
    (S : BulkSnapshot G.paint P G.ink.ordinaryEdge s C a)

/-- P3's tuple catalogue pays both the length-three predecessor
observation and the conditional quote for every ordinary role.  Both
come from the same P3 trace, not another set of random colors. -/
theorem path_original_quotes (z : Fin v) (r d j k l : Nat)
    (W : List (BulkWriter v G.p)) (α : 1≤G.amp) (e0 : 0≤e)
    (J : List (AtomTupleForecast v g c))
    (registered : S.rate.registers G.geometry r z W K α⊆J)
    (read : ∀ Y∈J,Box (scoreOf (Y.colorRows G.paint.stock G.status) G.tape -
        Y.predictedTaggedMass G.paint.bank G.paint.rounds G.paint.stock (allNativePorts v g) G.paint.keepRate)
        (3*δ+((v^Y.free:Nat):Rat)*(Y.range*((Y.tags.length:Rat)*e))))
    (norm : anchorSum P.base=(v:Rat))
    (listed : ∀ t,(⟨(G.cell t).source,(G.cell t).trials⟩ : BulkWriter v G.p)∈W)
    (active : ∀ x y,y∉G.gate.banned (.inl x)→P.queryEdge x y=true)
    (slot : ∀ i,anchorReject (P.staticSlot i)≤j) (edge : ∀ x,anchorReject (P.queryEdge x)≤k)
    (cap : ∀ x,(G.gate.banned (.inl x)).length≤l)
    (room : fullError v C δ e j k*(v:Rat)+(d:Rat)*C^4≤(v:Rat)/2)
    (η err : Rat) (toll : threeError v C δ e j k≤η)
    (debit : quoteCost v C G.amp δ e d j k l G.p≤err) :
    ThreeRows G P r η ∧ ∀ i,G.AllRows P r d i G.p err := by
  have seen := S.heard G.geometry r z W K α e0 (fun Y m=>read Y (registered m))
  refine ⟨seen.three_rows G (Nat.le_refl _) rfl rfl rfl norm slot edge toll,?_⟩
  intro i Y two good allow guards law t fixed raw entry near
  exact (G.full_prices seen norm listed active (slot i) edge cap room Y two good allow guards law t fixed raw entry near).weaken debit

end BHPT.AtomPrep.PinMerge.BulkBoard
