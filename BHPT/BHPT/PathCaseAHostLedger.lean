module
public import BHPT.PathCaseAOldHostPaid
public import BHPT.PathCaseAPairFeeBound
public import BHPT.PathCaseASignedReportKinds

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp AtomDecomposition PinSample
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {U : AtomDecomposition F K}
    {D : U.Trim} {R : D.body.Expansion} (B : BulkBoard R v c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {Y : NativeAnchorState U v O E} (done : Y.cur.done) (label : B.label=Y.cur.label)

include label done in
theorem path_host_ledger_actual (w : SourceWeight F) (z : Fin v) :
    B.hostLedger z w=Y.cur.measuredWeight (nonhubWeights U w) [z] := by
  rw [BulkBoard.hostLedger,measuredWeight,Orientation.series_map,label]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [measuredRow,Y.cur.full_placed done]
  apply congrArg List.sum
  change List.map _ (U i).anchors=List.map _ (U i).anchors
  apply List.map_congr_left
  intro a _
  have h : (D.body i).hubs=(U i).hubs := rfl
  by_cases x : Y.cur.label i a=z <;> simp [nonhubWeights,x,h]

variable {p : Rat} {good : U.Sound} {A : NativeAnchorState U v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W) (balance : A.cur.todoBalance W) {tr : Trace v}
    (hit : N.Reaches Y tr) {C : Nat} (terms : DegreeTerms U v C p)

include label hit in
theorem path_host_degree_paid
    (pass : ∀ a∈N.nonhubMenu balance terms,a.fail Y tr=false)
    {cold : Nat} (old : ∀ z,A.cur.measuredWeight (nonhubDegrees U) [z]≤(8+loadMultiple cold)*v)
    (z : Fin v) : B.hostLedger z (fun i=>(F i).graph.degree)≤(8+loadMultiple cold+loadMultiple C)*v := by
  rw [B.path_host_ledger_actual (hit.length_done N).2 label]
  have p := pass _ (List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩)
  have f := Nat.lt_of_not_ge (of_decide_eq_false p)
  have m := old z
  change Y.cur.measuredWeight (nonhubDegrees U) [z]≤_
  rw [Nat.add_mul]
  omega

include label done in
theorem path_host_link_paid {b : Nat} (paid : Y.Priced b) (z : Fin v) :
    B.hostLedger z (fun i=>(D.body i).linkDegree)≤Y.cur.S.hostCap+b := by
  apply Nat.le_trans _ (paid.actual z)
  have eq : (fun i=>(D.body i).linkDegree)=(fun i=>(U i).linkDegree) := rfl
  rw [eq,paid.stocks,B.path_host_ledger_actual done label,measuredWeight,sourceColumn]
  apply series_le
  intro i
  unfold measuredRow sourceRow
  apply DegreeLedger.sum_map_le
  intro a _
  by_cases e : Y.cur.label i a=z
  · simp only [e,List.mem_singleton,ite_true,nonhubWeights,anchorCharge]
    split <;> omega
  simp only [List.mem_singleton,ite_eq_right e]
  exact Nat.zero_le _

theorem path_host_debt_paid (H J : Nat) {h : Rat}
    (degree : ∀ z,B.hostLedger z (fun i=>(F i).graph.degree)≤H*v)
    (link : ∀ z,B.hostLedger z (fun i=>(D.body i).linkDegree)≤J)
    (room : B.pathRoleError*((H:Rat)*(v:Rat))+
      BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ*(J:Rat)≤(v:Rat)*h)
    (z : Fin v) : B.hostDebt z≤(v:Rat)*h := by
  apply Rat.le_trans _ room
  have d := Rat.natCast_le_natCast.mpr (degree z)
  rw [Rat.natCast_mul] at d
  exact rat_add_le (Rat.mul_le_mul_of_nonneg_left d B.window.err0)
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (link z)) B.publicCap_nonneg)

theorem path_census_debit_same (i : Fin g) (y : Fin v) (q : B.Field Rat)
    (ok : B.coefficients q) (e : Rat) :
    B.debit (B.census i y q ok) e=B.debit (B.census i y _ B.plain_coeffs) e := rfl

end BHPT.AtomPrep.PinMerge.BulkBoard
