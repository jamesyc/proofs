module
public import BHPT.SmallCoreSelectedPanelTipClosure
public import BHPT.SmallCoreSelectedJointFinish
public import BHPT.SmallCoreSelectedNamedGeometry

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner ExceptionalSelected Regular.Layout.SpreadMarch
open HeavyDateRoster ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
    (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "T" => (fun i : Fin K =>Z.exceptionalFamily (A.U.get i))
local notation "V" => (P.family Z A)
local notation "C" => (SelectedInputFamily.cells Z A)

set_option maxHeartbeats 2500000 in
theorem finish_reached_native {k μ ν floor : Nat} (nk : n≤k)
    (nonempty : A.U≠[]) (large : ∀ i,2≤(T i).size)
    (kind : ∀ i : Fin K,Fin (T i).order→Fin 3)
    (hf : (V).Fair Z A (V).heavy kind μ 27)
    (lf : (V).Fair Z A (fun i=> !(V).heavy i) kind ν 27)
    (meter : DonorMeters N) {tail : Z.HeavyWorld K}
    (h : TracedRun Z ((V).roster Z A kind) C A.U W floor ((V).heavyIds Z A)
        ((V).firstWorld Z A P.trace meter) tail)
    (heavy : ∀ x y : Fin N,x≠y→Series (fun i=>if x∈tail.pairs.selected i ∧ y∈tail.pairs.atGuest i then
        forestLoad (h.selected_issued Z (fun _=>[]) i) x else 0)≤9*K)
    (tips : List (Fin N×Nat))
    (heavyTips : tips.Perm ((h.completed Z).flatMap (fun r=>r.2.tips)++P.initialTipQuote Z A kind))
    {last : Z.LightWorld (t:=K)}
    (l : Z.LightRun (jobs Z ((V).roster Z A kind) C) A.U W ((V).lightIds Z A) (LightWorld.start Z tail tips) last)
    (endGuard : NativeGuard Z ((V).roster Z A kind) («C»:=C) (Q:=A.U) («W»:=W) (P.oldQ Z A kind)
      (P.heavyAmbient Z A) (SelectedInputFamily.actualTariff Z k) (P.initialHeadQuote Z A kind) (10^200)
      [] [] [] (last.carrier Z tail.pairs))
    (endTips : endGuard.tipBook.Perm last.invoice)
    (loads : ∀ x∈A.U,9800*K≤last.load Z x ∧ last.load Z x≤10200*K)
    (light : ∀ x∈A.U,∀ y∈A.U,y≠x→mass last.paidMarks (LightMark.pair x y)≤2*K) :
    Nonempty (Z.PaidLargeTape A k) := by
  let old := (V).firstWorld Z A P.trace meter
  let start := LightWorld.start Z tail tips
  let rows := (V).joinedDone Z A h l
  let H := (V).roster Z A kind
  have names := (V).joined_names Z A h l
  have bills := (V).joined_bill Z A h l (List.Perm.refl P.after) (List.Perm.refl tail.paid)
  have apart : ∀ x∈W,x∉A.U := fun x xW xU=>
    (List.nodup_append.mp Z.exception_separate).2.2 x (List.mem_append_left _ (A.peel.remain xU)) x xW rfl
  have oldD : ∀ y∈W,(targetsInto (Z.internalDebits++P.heavyAmbient Z A) W y).length≤width n Paper.R := by
    intro x _
    have cleared : targetsInto (P.heavyAmbient Z A) W x=[] := no_rest_targets Z _ x (P.ambient_scope Z A)
    rw [target_into_append,cleared,List.append_nil]
    exact Nat.le_trans (List.length_filter_le ..) (Z.internal_rest_bound x)
  have bound := endGuard.paid_W_bound Z H oldD
  have wa : ∀ y∈W,(targetsInto (Z.internalDebits++last.history) W y).length≤
      (W).length/6+coreBudget n Paper.R+width n Paper.R := by
    intro y hy
    have b := bound y hy
    change (targetsInto (Z.internalDebits++last.history) W y).length≤width n Paper.R+(W).length/6+coreBudget n Paper.R at b
    omega
  have tallyW : ∀ y∈W,forestLoad last.invoice y≤Paper.actualOldSlack n+k/2 := by
    intro y _
    rw [←DonorMeters.forestLoad_perm endTips]
    exact endGuard.tips y
  have tipsW := P.original_donor_tip_cap Z A kind h l
    (by simpa only [rows,SelectedInputFamily.joinedDone,List.map_append] using names) heavyTips tallyW
  have terminal_read (x : Fin N) : forestLoad (rows.flatMap (fun d=>d.2.selectedBill Z H)) x=last.load Z x := by
    rw [(V).light_read Z A (last:=tail) l,show start.load Z x=tail.loads x from rfl,(V).heavy_read Z A h]
    change _=0+_+_
    rw [Nat.zero_add]
    unfold forestLoad
    rw [mass_flat]
    change mass ((h.completed Z)++(l.completedRows Z tail.pairs)) _=_
    rw [mass_append_exact]
    have one (L : List ((i : Fin K)×CompletedRow Z H C A.U W i)) :
      mass L (fun d=>forestLoad (d.2.selectedBill Z H) x)=mass L (fun d=>(V).issued Z A d x) := by
      unfold mass
      apply congrArg List.sum
      apply List.map_congr_left
      intro d _
      change forestLoad (d.2.selectedBill Z H) x=(V).issued Z A d x
      unfold CompletedRow.selectedBill SelectedInputFamily.issued
      exact (DonorMeters.forestLoad_perm (((V).row d.1).date.sampled_todo.map _) x).symm
    change mass (h.completed Z) (fun d=>forestLoad (d.2.selectedBill Z H) x)+
      mass (l.completedRows Z tail.pairs) (fun d=>forestLoad (d.2.selectedBill Z H) x)=_
    rw [one (h.completed Z),one (l.completedRows Z tail.pairs)]
  have tipsQ := P.original_panel_tip_cap Z A kind rows names nk (fun x xU=>by rw [terminal_read];have e:=(loads x xU).2;omega)
  obtain ⟨R,f,find,live,exact⟩ := Z.original_completion_of_rows A P kind C rows names last.timeline bills wa tipsW tipsQ
  exact (V).finish_joined Z A h l R f find live exact nonempty large hf lf
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) apart heavy loads light

end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
