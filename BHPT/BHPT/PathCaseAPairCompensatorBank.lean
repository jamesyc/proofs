module
public import BHPT.PathCaseAPairGuarded
public import BHPT.PathCaseAPairFreshDirect
public import BHPT.PathCaseAPairPredecessor
public import BHPT.PathCaseAPairOldDirect

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d t c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η a : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E}
    {W : List (Fin g)} {tr : Trace v} (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (order : ∀ i,(D i).newOrder=(U i).newOrder)
    (N : NativeAnchorRun good p A W) (reach : N.Reaches Z tr)

include order reach in
theorem path_direct_split (z : Fin v) (f : SourceFare F) :
    anchorBill U (filterFare (directFareRead U ((aux P).tags H.status H.tape) z f)
      (activeGuard H r z Z.cur.label)) Z.cur.label =
    oldDirect A ((aux P).tags H.status H.tape) z f+
      newBill U (postedOriginal (U:=U) H P r z f Z.cur.label) := by
  rw [anchorBill,oldDirect,newBill,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [AnchorTopology.anchors,List.map_append,List.sum_append]
  apply congrArg (·+_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro y old
  have no : y∉(D i).newOrder := fun m=>
    (List.nodup_append.mp (good i).anchorsDistinct).2.2 y old y (order i ▸ m) rfl
  rw [filterFare,activeGuard,ite_eq_right no,ite_eq_left rfl,
    BulkPulse.retained _ reach (List.mem_append_left _ old)]

variable {L : Fin g→Nat} (base : U.Costed t v L) (dom : D.Recrop U)
    (w0 : 0<t) (few : g≤2*v)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (a0 : 0≤a) (z : Fin v) {f : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (path : ∀ i,H.OriginalRails U r pair cap b d i)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (bal : A.cur.todoBalance W) (ok : H.OriginalPosted P pair cap b N)
    (empty : ∀ i,(A.cur.A i).1=0)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat))

include base dom w0 few bound under a0 path order full room e0 bal ok reach empty price direct p0 rate in
theorem path_mean_to_bank :
    (v:Rat)*fareMean f z N tr ≤
      banked A ((aux P).tags H.status H.tape) z f+
      (v:Rat)^2*rawResidual (pricedPulse U H.bank.roster ((aux P).tags H.status H.tape) r z f) N tr+
      driftBill v d t c₀ a C η := by
  have q := path_mean_guarded H P path dom bound (fun i Y two=>full i Y (by omega))
    e0 p0 a0 N bal ok reach rate empty price z f (fun i x=>under i x)
  have b := direct_grouped z Z.cur.label (activeGuard H r z Z.cur.label)
    base base bound under a0 few w0
  rw [path_direct_split H P order N reach] at b
  have b' := path_new_ceiling H P base dom bound a0 z under path order full room e0 N bal ok reach empty direct
  unfold banked driftBill
  grind

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
