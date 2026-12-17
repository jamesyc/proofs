module
public import BHPT.SmallCorePhysicalNoncycleMass

@[expose] public section

/-! The noncycle stock is fixed before choosing the repair cycle.
Because the physical panel leaves exactly this graph after any
valid cycle selection, the demand calculation is noncircular. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies.Prescribed

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

noncomputable def physicalNoncycle (used : List (Orientation.Arc (m+1+p))) :
    Graph (m+1+p) := by
  classical
  let pred := fun e : Edge (m+1+p) => decide (Z.noncycleRegular e.low e.high ∧ e.val∉used)
  exact ⟨(Edge.complete _).filter pred,(Edge.complete_nodup _).filter pred⟩

theorem mem_physical_noncycle {used : List (Orientation.Arc (m+1+p))} {e : Edge (m+1+p)} :
    e∈(Z.physicalNoncycle used).edges ↔ Z.noncycleRegular e.low e.high ∧ e.val∉used := by
  classical
  simp only [physicalNoncycle,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Edge.mem_complete _,h⟩⟩

theorem exact_panel_remainder {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
    (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (room : Z.PanelRoom)
    (fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→Orientation.name (x,y)∈used)
    (inside : ∀ i : Fin Z.l,∀ u v : Fin (width n R),u≠v→
      Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc i).toFun v)∈used)
    (e : Edge (m+1+p)) :
    (e.val∉used ∧ ¬Z.newPanelEdge A l3 used room e.val) ↔ e∈(Z.physicalNoncycle used).edges := by
  have name : Orientation.name (e.low,e.high)=e.val := by
    have lt : e.low.val≤e.high.val := Nat.le_of_lt e.property
    rw [Orientation.name,ite_eq_left lt]
    rfl
  rw [←name,Z.remaining_edge_iff A l3 used room fringe inside e.low_ne_high,Z.mem_physical_noncycle,name]

noncomputable def physicalDefect (used : List (Orientation.Arc (m+1+p))) (e : Edge Z.l) : Nat :=
  missingMass (Z.pairAvailable (Z.physicalNoncycle used) e.low e.high)

/-- Exact noncycle invoice is the actual size of the precomputed
physical noncycle stock, independent of the repair cycle. -/
theorem layout_invoice_total (used : List (Orientation.Arc (m+1+p)))
    {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
    (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
    (payable : ∀ e∈(withoutCycle Z.l).edges,∀ i,
      debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used) e i≤
        width n R*invoice (withoutCycle Z.l) C (width n R) e i) :
    Series (rowBill (withoutCycle Z.l) (width n R) (invoice (withoutCycle Z.l) C (width n R))
      (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))=(Z.physicalNoncycle used).edges.length := by
  let H := withoutCycle Z.l
  let bill := rowBill H (width n R) (invoice H C (width n R)) (debitInvoice H C (Z.physicalDefect used))
  have x := Z.actual_noncycle_mass (Z.physicalNoncycle used)
    (fun e em => (Z.mem_physical_noncycle.mp em).1)
  have y := actual_rounded_invoice H C (width n R) (Z.physicalDefect used) payable
  change (Z.physicalNoncycle used).edges.length+mass H.edges (Z.physicalDefect used)=H.edges.length*(width n R*width n R) at x
  change mass (List.finRange Z.l) bill+mass H.edges (Z.physicalDefect used)=_ at y
  change Series bill=(Z.physicalNoncycle used).edges.length
  have eq : Series bill=mass (List.finRange Z.l) bill := by
    simp [Series,mass,List.finRange,List.map_ofFn,Function.comp_def]
  rw [eq]
  omega

/-- For original demand counts measured after fringe payment, this
produces the real cycle and all exact corrected pair bills. The
remaining scalar promises are explicit around the rounded choice. -/
theorem native_mixed_rejoin (used : List (Orientation.Arc (m+1+p))) (T : Fin Z.l→Nat)
    (u rate : Nat)
    {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
    (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
    (b0 : 0<width n R) (l4 : 4≤Z.l)
    (room : ∀ i,2*(width n R*width n R)≤T i)
    (massConservation : Series T=(Z.physicalNoncycle used).edges.length+Z.l*(width n R*width n R))
    (margin : ∀ e i,endpoint e i→u≤invoice (withoutCycle Z.l) C (width n R) e i ∧
      debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used) e i≤
        width n R*(invoice (withoutCycle Z.l) C (width n R) e i-u))
    (cutRoom : rate≤u*(Z.l/2-2))
    (rowError : ∀ A : CycleChoice (differences T
      (rowBill (withoutCycle Z.l) (width n R) (invoice (withoutCycle Z.l) C (width n R))
        (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))) (width n R),
      (∀ i,A.debit i≤T i)→ ∀ i,-(rate:Int)≤A.correction i ∧ A.correction i≤(rate:Int)) :
    Nonempty (CorrectedRows (withoutCycle Z.l) T (width n R) u
      (invoice (withoutCycle Z.l) C (width n R)) (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used))) := by
  let H := withoutCycle Z.l
  let w := invoice H C (width n R)
  let h := debitInvoice H C (Z.physicalDefect used)
  have off (e : Edge Z.l) (i : Fin Z.l) (no : ¬endpoint e i) : w e i=0 ∧ h e i=0 :=
    ⟨invoice_off H C _ e i no,debitInvoice_off H C _ e i no⟩
  have old (e : Edge Z.l) (_ : e∈H.edges) (i : Fin Z.l) : h e i≤width n R*w e i := by
    by_cases m : endpoint e i
    · exact Nat.le_trans (margin e i m).2 (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    · simp [(off e i m).2]
  have total := Z.layout_invoice_total used C old
  apply mixed_flow_rejoin T w h b0 l4 room (invoice_complement H C _) off margin
  · rw [total]
    exact massConservation
  · exact cutRoom
  · exact rowError

end BHPT.SmallCore.Regular.Layout
