module
public import BHPT.PhysicalActiveFloor
public import BHPT.PathCaseAOrigPrimaryFloor
public import BHPT.PathCaseAOrigPrimaryGuard
public import BHPT.PathCaseAOrigPrimaryAlarm

@[expose] public section

/-! The entire new-label part of the primary lower estimate. All
observables are on the same run. The only terms to pay before it
are the frozen initial score and the posted old/predecessor bank. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d w c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E}
    {W : List (Fin g)} {tr : Trace v}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

variable {t : Nat} {L M : Fin g→Nat}
    (cost : D.Costed w v M) (w0 : 0<t) (few : g≤2*v)
    (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (path : ∀ i,H.OriginalRails U r pair cap b d i)
    (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.OriginalPosted P pair cap b N) (reach : N.Reaches Z tr) (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat))



variable {τ : Rat}
    (τ0 : 0<τ)
    (lh : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ 1)≤v)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3))≤v)

include cost w0 few base dom bound path order full room e0 bal ok reach empty price direct p0 rate in
theorem original_active_floor (label : H.label=Z.cur.label)
    (pass : ∀ a∈N.originalLowerMenu R cost base dom price direct r H.bank.roster
      ((aux P).tags H.status H.tape) bound bal p0 rate τ0 lh ld,a.fail Z tr=false)
    (X : U.Scaffold v) (fit : ∀ i,(F i).order≤v)
    (retain : ∀ i,∀ x∈(U i).skeleton,Z.cur.label i x∈X.occupied i)
    (strict : labelMultiplicity Z.cur.S.charges z<Z.cur.S.hostCap)
    {D₀ k m j u t₀ : Nat}
    (done : Z.cur.done) (post : Z.ShortReady X.hub t₀ pair cap cap) (pair0 : 0<pair)
    (deg : ∀ i,(rosterIncidence X.hub i).length≤D₀)
    (diag : (D₀+1)^t₀≤k) (width : (D₀+1)^t₀+(cap+cap)+(cap+cap)≤m)
    (s : U.SmallCapture k u Z.cur.label)
    (a : ∀ Y : List (Fin v),Y.length≤m→U.mass (onSet (U.tariff [.both]) Z.cur.label Y)≤j) :
    (v:Rat)*(A.cur.measuredWeight R.primaryWeight [z]:Rat)+
      banked A ((aux P).tags H.status H.tape) z (asFare R.primaryWeight) ≤
    (v:Rat)*H.primaryCount z+
      activeFee v d t c₀ (stopBudget v t₀ D₀ cap X.columnCap j u) C η τ := by
  have a₁ := original_primary_new_floor H P cost w0 few base dom bound z path order full room e0 N bal
    ok reach empty price direct p0 rate label
  have a₂ := N.originalLower_paid R cost base dom price direct r H.bank.roster
    ((aux P).tags H.status H.tape) bound bal p0 rate τ0 lh ld pass z
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  have a₃ := Rat.mul_le_mul_of_nonneg_left (original_stops_paid Z z X base dom H cost good fit retain
    strict done post pair0 deg diag width s a) (Rat.pow_nonneg (n:=4) c0)
  unfold activeFee
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
