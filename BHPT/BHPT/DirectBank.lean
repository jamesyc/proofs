module
public import BHPT.DirectAlarm

@[expose] public section

/-! After one predecessor payment, only the old skeleton and old pins
still carry direct-edge tags. All adaptive dependence is charged to
the revealed run, with its original (not squared-per-child) tariff. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d w c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

noncomputable def oldDirect (A : NativeAnchorState D v O E) (T : AnchorTags v g)
    (z : Fin v) (f : SourceFare F) : Rat :=
  ((List.finRange g).map fun i =>
    ((D i).old.map fun x => directFareRead D T z f i x (A.cur.label i x)).sum).sum

noncomputable def banked (A : NativeAnchorState D v O E) (T : AnchorTags v g)
    (z : Fin v) (f : SourceFare F) : Rat :=
  newBill D (baseFare T z f)+oldDirect A T z f

theorem direct_split (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    (z : Fin v) (f : SourceFare F) :
    anchorBill D (filterFare (directFareRead D ((aux P).tags H.status H.tape) z f)
      (activeGuard H r z Z.cur.label)) Z.cur.label =
    oldDirect A ((aux P).tags H.status H.tape) z f+
      newBill D (postedDirect H P r z f Z.cur.label) := by
  rw [anchorBill,oldDirect,newBill,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [AnchorTopology.anchors,List.map_append,List.sum_append]
  apply congrArg (·+_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro y old
  have no : y∉(D i).newOrder := fun m =>
    (List.nodup_append.mp (good i).anchorsDistinct).2.2 y old y m rfl
  rw [filterFare,activeGuard,ite_eq_right no,ite_eq_left rfl,
    BulkPulse.retained _ hit (List.mem_append_left _ old)]

def driftBill (v d w c₀ : Nat) (a C η : Rat) : Rat :=
  singleLoss v d c₀ C η a + crossBudget v w a C +
    (v:Rat)^2*(48*(a*C*C*directLoss v d C η))

variable {t : Nat} {L M : Fin g→Nat}
    (cost : D.Costed w v M) (w0 : 0<w) (few : g≤2*v)
    (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (path : ∀ i,H.Rails r pair cap b d i)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.Posted P pair cap b N) (reach : N.Reaches Z tr) (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat))

include cost w0 few base dom bound a0 under path full room e0 bal ok reach empty price direct p0 rate in
theorem mean_to_bank :
    (v:Rat)*fareMean f z N tr ≤
      banked A ((aux P).tags H.status H.tape) z f+
      (v:Rat)^2*rawResidual (pricedPulse D H.bank.roster ((aux P).tags H.status H.tape) r z f) N tr+
      driftBill v d w c₀ a C η := by
  have quote (i x) : 0≤f i x ∧ f i x≤a*(U.fixedTest i [] x:Rat) := by
    have h := under i x
    exact h
  have m := mean_guarded H P path bound (fun i Y two => full i Y (by omega))
    e0 p0 a0 N bal ok reach rate empty dom price z f quote
  have q := direct_grouped z Z.cur.label (activeGuard H r z Z.cur.label)
    cost base bound under a0 few w0
  rw [direct_split H P _ reach] at q
  have b' := direct_new H P base dom bound a0 z under path full room e0 N bal ok reach empty direct
  rw [pulse_eq H P] at b'
  unfold banked driftBill
  grind

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
