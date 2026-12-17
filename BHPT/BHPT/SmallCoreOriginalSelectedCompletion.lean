module
public import BHPT.SmallCoreActualSelectedTail
public import BHPT.SmallCoreActualSelectedCells
public import BHPT.SmallCoreSelectedFinalFrames
public import BHPT.SmallCoreNativeTipReplay

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner MultiLeaf PartialEmbedding
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "Q" => (Z.exceptionPassive++A.U)
local notation "W" => Z.restLabels
local notation "V" => (Q++W)
local notation "J" => (fun i : Fin K => Z.exceptionalFamily (A.U.get i))
abbrev OriginalRows := ∀ i : Fin K,
  NativeSelectedInput (m:=K) (A.M.original (A.U.get i) (List.get_mem _ _)) Z.hostGraph

variable (rows : Z.OriginalRows A)

private theorem tip_charge_same {T : Tree} {H H' : Graph N}
    {L L' : List (Fin T.order)} (f : PartialEmbedding T.graph H L)
    (g : PartialEmbedding T.graph H' L') (palette : List (Fin N))
    (same : ∀ u∈T.coreLabels,f.image u=g.image u) :
    tipCharge f palette=tipCharge g palette := by
  unfold tipCharge
  have filters : T.coreLabels.filter (fun u=>decide (f.image u∈palette))=
      T.coreLabels.filter (fun u=>decide (g.image u∈palette)) :=
    List.filter_congr (fun u hm=> by rw [same u hm])
  rw [filters]
  apply List.map_congr_left
  intro u um
  rw [same u (List.mem_filter.mp um).1]

/-- Raw terminal receipt of the actual heavy and stopped-light
chronology. Embeddings are of the original induced cores; passive
leaves are still owned by their immutable earlier snapshots. -/
structure OriginalSelectedCompletion (k : Nat) where
  live : (i : Fin K)→List (Fin ((J i).order))
  placed : ∀ i, PartialEmbedding (J i).graph Z.hostGraph (live i)
  covers : ∀ i,(live i).Perm (J i).coreLabels
  keep : ∀ i u,u∈(rows i).old→(placed i).image u=(rows i).core.image u
  passiveOld : ∀ i u,u∈(rows i).earlier.tips→(rows i).earlier.paidAt.image u∈Z.exceptionPassive
  noNewPassive : ∀ i u,u∈live i→u∉(rows i).old→(placed i).image u∉Z.exceptionPassive
  scope : ∀ i u,u∈live i→(placed i).image u∈V
  selected : ∀ i u,u∈(rows i).date.selected→(placed i).image u∈A.U
  oldOffW : ∀ i e,e∈(rows i).earlier.bill→e.low∉W∧e.high∉W
  paid : List (Edge N)
  spreadPaid : List (Edge N)
  corePaid : List (Edge N)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits paid
  split : paid.Perm (A.last++spreadPaid++corePaid)
  spreadExact : ∀ e,onPanel Z.exceptionAndPassive e →
      (e∈spreadPaid ↔ crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e)
  coreScope : ∀ e∈corePaid,(e.low∈W∨e.high∈W)∨(e.low∉Z.exceptionPassive ∧ e.high∉Z.exceptionPassive)
  invoice : paid.Perm (A.peelPaid++(List.finRange K).flatMap
    (fun i=>(placed i).payment (fun _=>true)++(rows i).earlier.bill))
  fresh : (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++paid)).edges
  degree : ∀ y∈W,(targetsInto (Z.internalDebits++paid) W y).length≤
    (List.length W)/6+coreBudget n Paper.R+width n Paper.R
  waitW : ∀ y∈W,forestLoad ((List.finRange K).flatMap (fun i=>tipCharge (placed i) W)) y≤
    Paper.actualOldSlack n+k/2
  waitOther : ∀ y∈Q,forestLoad ((List.finRange K).flatMap (fun i=>tipCharge (placed i) Q)) y≤k

namespace OriginalSelectedCompletion
variable {Z A rows}
variable {k : Nat} (C : Z.OriginalSelectedCompletion A rows k)

abbrev originalWeight (x i : Fin K) :=
  mass (rows i).date.selected (fun u => if (C.placed i).image u=A.U.get x then tipCount (J i) u else 0)

def blocked (y i : Fin K) :=
  decide (A.U.get y∈(C.live i).map (C.placed i).image)

/-- Compose fixed auxiliary tickets, the actual whole-core history,
measured fan tests and one Hall payment. This does not introduce
new geometric assumptions about the unpaid residual. -/
theorem finish_pair (nonempty : A.U≠[]) (large : ∀ i,2≤(J i).size)
    (place : (i : Fin K)→Fin (J i).order→Fin 3)
    (pair : ∀ i a b,a≠b→mass ((rows i).date.selected.filter (fun u=>place i u==a)) (tipCount (J i))+
      mass ((rows i).date.selected.filter (fun u=>place i u==b)) (tipCount (J i))≤6800*K)
    (cell : Fin K→Fin 3)
    (align : ∀ i u,u∈(rows i).date.selected→∀ x,(C.placed i).image u=A.U.get x→place i u=cell x)
    (load : ∀ x,9800*K≤mass (List.finRange K) (C.originalWeight x))
    (overlap : ∀ y x,x∈incoming cell y→
       mass (List.finRange K) (fun i=>if C.blocked y i then C.originalWeight x i else 0)≤20*K) :
    Nonempty (Z.PaidLargeTape A k) := by
  let frames (i : Fin K) :=
    (rows i).original_frame (C.placed i) (C.covers i) (C.keep i) (C.passiveOld i) (C.noNewPassive i) (large i)
  have liveEq (i) : (frames i).live=C.live i++(rows i).earlier.tips := rfl
  have coreLive (i) : (J i).coreLabels⊆(frames i).live := fun _ h=>
    List.mem_append_left _ ((C.covers i).symm.subset h)
  have coreName (i u) (h : u∈C.live i) : (frames i).placed.image u=(C.placed i).image u :=
    (rows i).original_frame_image (C.placed i) (C.covers i) (C.keep i) (C.passiveOld i)
      (C.noNewPassive i) (large i) u h
  have tipName (i u) (h : u∈(rows i).earlier.tips) : (frames i).placed.image u=(rows i).earlier.paidAt.image u :=
    (rows i).original_frame_tip_image (C.placed i) (C.covers i) (C.keep i) (C.passiveOld i)
      (C.noNewPassive i) (large i) u h
  have allGone (i u) (h : u∈(rows i).date.selected) :
      ∀ t,t∈withheldLeaves (J i).graph u→t∉(frames i).live :=
    (rows i).original_frame_selected_unspent (C.placed i) (C.covers i) (C.keep i) (C.passiveOld i)
      (C.noNewPassive i) (large i) u h
  let sites := fun i=>(rows i).date.selected
  have only (i u) (h : u∈sites i) : u∈C.live i :=
    (C.covers i).symm.subset ((rows i).date.allCore.mem_iff.mp
      (List.mem_append_right _ ((rows i).date.selectedLater h)))
  have active (i u) (h : u∈sites i) : (frames i).placed.image u∈A.U :=
    (coreName i u (only i u h)).symm ▸ C.selected i u h
  have ds : A.U.Nodup := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1.sublist
    A.peel.remain_sublist_native
  have nd (i) : (sites i).Nodup := (List.nodup_append.mp (rows i).date.picked).1
  have present (i) : sites i⊆(frames i).live :=
    fun _ h=>List.mem_append_left _ (only i _ h)
  let S := selected_of_images frames A.U rfl sites nd present active
  have equal (x i) : S.weight x i=C.originalWeight x i := by
    calc
      S.weight x i = mass (sites i) (fun u=>if (frames i).placed.image u=rosterAt A.U rfl x then tipCount (J i) u else 0) :=
        selected_of_images_weight frames A.U rfl sites nd present active ds allGone x i
      _ = C.originalWeight x i := by
        unfold originalWeight mass
        apply congrArg List.sum
        apply List.map_congr_left
        intro u um
        rw [coreName i u (only i u um)]
        rfl
  have block (y i) : frameBlocked frames (rosterAt A.U rfl) y i=C.blocked y i := by
    apply frame_blocked_original frames A.U rfl i y (C.live i) (rows i).earlier.tips
      (C.placed i).image (liveEq i) (coreName i)
    intro u um h
    have adm := C.passiveOld i u um
    have x := (A.peel.remain (List.get_mem A.U y))
    exact (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2
      _ x _ adm (h.symm.trans (tipName i u um))
  have orient (i u) (h : u∈sites i) (x) (address : (frames i).placed.image u=rosterAt A.U rfl x) :
      place i u=cell x := by
    exact align i u h x ((coreName i u (only i u h)).symm.trans address)
  have two : ∀ y i,mass (incoming cell y) (fun x=>S.weight x i)≤6800*K :=
    selected_of_images_pair frames A.U rfl sites nd present active ds allGone place pair cell orient
  have tests := S.measured cell
    (fun x=>by
      rw [show S.weight x=C.originalWeight x from funext (equal x)]
      exact load x)
    (fun y x h=>by simpa only [equal,block] using overlap y x h) two
  have outer (i u) (h : u∈(frames i).live) : (frames i).placed.image u∈V := by
    rw [liveEq] at h
    rcases List.mem_append.mp h with core|tip
    · rw [coreName i u core]
      exact C.scope i u core
    · rw [tipName i u tip]
      exact List.mem_append_left _ (List.mem_append_left _ (C.passiveOld i u tip))
  have split (i) : ((C.placed i).payment (fun _=>true)++(rows i).earlier.bill).Perm
      ((frames i).placed.payment (fun _=>true)) :=
    (rows i).original_frame_bill (C.placed i) (C.covers i) (C.keep i) (C.passiveOld i) (C.noNewPassive i) (large i)
  have allBill : ∀ L : List (Fin K),(L.flatMap (fun i=>(C.placed i).payment (fun _=>true)++(rows i).earlier.bill)).Perm
      (L.flatMap (fun i=>(frames i).placed.payment (fun _=>true))) := by
    intro L
    induction L with
    | nil => exact .nil
    | cons x xs ih => simpa only [List.flatMap_cons] using (split x).append ih
  have fence (i) : (frames i).placed.DonorCoreFence W :=
    donor_fence_of_invoice (C.placed i) (frames i).placed W (coreName i)
      (fun _ h => List.mem_append_left _ h) (split i) (C.oldOffW i)
      (donor_fence_of_core (C.placed i) W (C.covers i).subset)
  have wait (L : List (Fin N)) {y} (hy : y∈L) :
      mass (List.finRange K) (fun i=>(frames i).waitAt y)≤
      forestLoad ((List.finRange K).flatMap (fun i=>tipCharge (C.placed i) L)) y := by
    have part := wait_le_original_tips (U:=List.finRange K) frames L (fun i _ => large i) (fun i _=>coreLive i) hy
    have eq : (fun i=>tipCharge (frames i).placed L)=(fun i=>tipCharge (C.placed i) L) :=
      funext (fun i => tip_charge_same (frames i).placed (C.placed i) L
        (fun u h=>coreName i u ((C.covers i).symm.subset h)))
    rwa [eq] at part
  exact Z.make_paid_large_tape A nonempty tests C.fresh large coreLive C.run C.split C.spreadExact
    C.coreScope (C.invoice.trans ((allBill _).append_left _)) outer fence C.degree
    (fun y hy=>Nat.le_trans (wait W hy) (C.waitW y hy)) (fun y hy=>Nat.le_trans (wait Q hy) (C.waitOther y hy))

theorem finish (nonempty : A.U≠[]) (large : ∀ i,2≤(J i).size)
    {kind : Fin K→Bool}
    (book : NamedCellBook (fun i=>(rows i).date.selected) (fun i=>tipCount (J i)) kind K)
    (cell : Fin K→Fin 3)
    (align : ∀ i u,u∈(rows i).date.selected→∀ x,(C.placed i).image u=A.U.get x→book.place i u=cell x)
    (load : ∀ x,9800*K≤mass (List.finRange K) (C.originalWeight x))
    (overlap : ∀ y x,x∈incoming cell y→
       mass (List.finRange K) (fun i=>if C.blocked y i then C.originalWeight x i else 0)≤20*K) :
    Nonempty (Z.PaidLargeTape A k) := by
  exact C.finish_pair nonempty large book.place (fun i j l h=>Nat.le_of_lt (book.pair i j l h))
    cell align load overlap

end OriginalSelectedCompletion
end BHPT.SmallCore.Regular.Layout
