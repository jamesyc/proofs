module
public import BHPT.PhysicalNegativeRoll

@[expose] public section

/-! The actual §6(E) new-source transfer in one pressure execution.
Strictness, old-label protection, rejection and adaptive signed
fluctuations follow from the pre-filed menus on these exact draws. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion SmallMenu

variable {v g K w l n m e c₀ : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    (R : (S.result crop).Expansion)
    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v exp z C₀)
    (dom : (S.result crop).Recrop S.uncut)
    (l0 : 0<l) (sc : AnchorScale w K v) (cheap : w≤(max 2 v.log2)^2)

    {p C τ η : Rat} (terms : DegreeTerms (S.result crop) v c₀ p)
    {Z : List (Fin v)} {r pair Ld D₀ Q₀ c k b u : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (drift : ∀ y,B.fixedDrift (X.pinRow (S.uncut.tariff [Hop.both])) y≤(Q₀:Rat)*(v:Rat))
    (mesh : 4*m*Q₀≤blockSize v e)
    (cap : ∀ y,X.oldPaid (S.uncut.tariff [Hop.both]) [y]≤2329*v)
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (pin : ∀ a∈X.widePinAlarms B ready.pos (modest_short ready.original X.valid.no_hub ready.fits
      [Hop.both] (by decide)) drift mesh,a.signal q=false)
    (mask : 4*2^e*m*c₀≤v) (τ0 : 0<τ)
    (lh : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ 1)≤v)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3))≤v)

variable
    (N : NativeAnchorRun (S.sound crop) p (S.freshStart crop X (B.allocation paid) pair (thinLoad v Ld)) (S.freshStart crop X (B.allocation paid) pair (thinLoad v Ld)).cur.todo)
    {Y : NativeAnchorState (S.result crop) v (X.oldSlots (B.allocation paid))
      (X.oldEdges (B.allocation paid))} {tr : Trace v} (hit : N.Reaches Y tr)
    (G : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (bound : ((aux P).tags G.status G.tape).Bounded C)
    (pass : ∀ a∈S.negativeMenu crop X R cost ready dom l0 sc cheap terms k
      ((aux P).tags G.status G.tape) bound N (S.freshStart crop X (B.allocation paid) pair (thinLoad v Ld)).cur.todo_balanced mask τ0 lh ld,a.fail Y tr=false)

local notation "load" => thinLoad v Ld
local notation "start" => S.freshStart crop X (B.allocation paid) pair load
local notation "rail" => railWidth v w K l r D₀ pair load load

set_option maxHeartbeats 2000000 in
include pin hit pass cap in
theorem paid_new_primary
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (links : ∀ y,PinSample.fibreSum ((B.fixedScores (X.pinRow S.linkRates) y).map Prod.snd) q≤
      loadMultiple c₀*v)
    (K0 : w≤K) (positive : 0<Ld) (rich : (8+3*loadMultiple c₀)*Ld≤w)
    (short : Y.ShortReady X.hub r pair load load)
    (pair0 : 0<pair) (deg : ∀ i,(rosterIncidence X.hub i).length≤D₀)
    (width : (D₀+1)^r+(load+load)+(load+load)≤m)
    (s : S.uncut.SmallCapture ((D₀+1)^r+b) u G.label)
    (roster : G.bank.roster=X.hub) (radius : G.reach=r) (label : G.label=Y.cur.label)
    (post : G.Posted P pair load load N) (rk : 2*k≤r)
    (full : ThreeRows G P k η) (room : rowLoss v rail C η≤(v:Rat)/2) (e0 : 0≤η)
    (y : Fin v) :
    (v:Rat)*((start).cur.measuredWeight R.primaryWeight [y]:Rat)+
      banked (start) ((aux P).tags G.status G.tape) y (asFare R.primaryWeight) ≤
    (v:Rat)*G.primaryCount y+
      activeFee v rail w c₀ (stopBudget v r D₀ load X.columnCap (wideCost v m e) u) C η τ := by
  have fresh := S.tax_initial X B paid ready.positive history bills chron skelLedger K0 ready.pos links
  have stocks := S.start_stocks crop N (home:=G.bank.roster) (radius:=G.reach) (pair:=pair) (cap:=load) (b:=load)
    (fun Y i h row => row.tags=(aux P).tags G.status G.tape ∧
      row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)) post
  have strict := S.tax_strict crop ready.positive l0 ready.few sc cheap terms N (start).cur.todo_balanced
    fresh stocks positive rich short (tr:=tr)
    (fun a b=>pass a (List.mem_append_left _ (List.mem_append_left _ b))) y
  have wide := S.wide_release crop X B ready.few ready.pos ready.original ready.fits drift mesh
    cap paid pin terms.lawful terms.rate mask N dom (start).cur.todo_balanced hit
    (fun a b=>pass a (List.mem_append_left _ (List.mem_append_right _ b)))
  have keep := S.retained_spine crop X N hit _ (S.fresh_preserves crop X (B.allocation paid) pair load)
  have rails : ∀ i,G.Rails k pair load load rail i := by
    rw [←radius]
    exact S.nativeRails crop ready.positive l0 ready.few G (by rwa [roster]) (by rwa [radius])
      pair0 (Nat.succ_pos _)
  have simple := S.paired_price l0 ready.few ready.pos sc ready.fits
  have paired := group_price ready.original ready.fits ready.nohub ready.few ready.pos terms.large
    [.direct] (by decide)
  rw [label] at s
  refine active_floor G P cost ready.positive ready.few ready.original dom bound y rails full
    room e0 N (start).cur.todo_balanced post hit (S.fresh_empty crop X (B.allocation paid) pair load)
    simple paired terms.lawful terms.rate τ0 lh ld label ?_ X ready.fits keep strict
    (hit.length_done N).2 short pair0 deg (Nat.le_add_right _ b) width s wide
  rw [roster]
  exact fun a b=>pass a (List.mem_append_right _ b)

end BHPT.AtomPrep.Decomp.Stage
