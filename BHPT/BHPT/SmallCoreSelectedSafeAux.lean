module
public import BHPT.SmallCoreSelectedPrimitiveCaps

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch

variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "q₀" => (A.U.length+Z.exceptionPassive.length)

def SafeAux (L : List (Fin N×PrimitiveBill N)) : Prop :=
  ∀ r∈L,mass r.2.auxiliary Prod.snd≤10^33*A.U.length ∧ ∀e∈r.2.auxiliary,e.1∈A.U++Z.exceptionPassive

variable (shape : p<8*A.U.length)
include shape
theorem safe_single {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory A.M L E) : SafeAux Z A (S.originalBills Z A.M) := by
  induction S with
  | nil => exact fun _ h=>False.elim (List.not_mem_nil h)
  | @add y L E hy s kept source sub nd₁ fresh lo hi rest ih =>
    intro r h
    rcases List.mem_cons.mp h with rfl|hm
    · have ys := ((A.M.in_group y .single).mp hy).1
      have stock := ((A.M.original y ys).bounds s.root source).2.1
      rw [show Z.exceptionPassive.length=p by simp [exceptionPassive]] at stock
      constructor
      · change tipCount (Z.exceptionalFamily y) s.root+0≤_
        omega
      · intro e em
        rw [List.eq_of_mem_singleton em]
        exact List.mem_append_left _ (s.placed.symm ▸ ys)
    exact ih r hm

theorem safe_cyclic {E : List (Edge (m+1+p))} {jp : 0<AuxiliaryJ}
    (C : Z.CyclicMenuReceipt A.M E jp) : SafeAux Z A (C.primitiveLedger Z A) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  have ys : cyclicAddress A.M i∈A.U := ((A.M.in_group _ .cyclic).mp (List.get_mem _ i)).1
  change mass (C.cyclicPrimitive Z A i).auxiliary Prod.snd≤_ ∧ ∀e∈(C.cyclicPrimitive Z A i).auxiliary,_
  unfold CyclicMenuReceipt.cyclicPrimitive
  simp only [C.listed,List.map_map,Function.comp_def,C.placed]
  constructor
  · rw [mass,List.map_map]
    simp only [Function.comp_def]
    apply Nat.le_trans (m:=mass (List.finRange AuxiliaryJ) (fun _=>q₀))
    · apply DegreeLedger.sum_map_le
      intro j _
      apply Nat.le_of_lt
      apply ((A.M.original _ ys).bounds _ _).2.1
      apply C.source i ys
      rw [C.listed]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    rw [mass_const,List.length_finRange,show Z.exceptionPassive.length=p by simp [exceptionPassive]]
    unfold AuxiliaryJ
    omega
  intro e em
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp em
  exact List.mem_append_left _ (((A.M.in_group _ .cyclic).mp (List.get_mem _ _)).1)

theorem safe_guard (P : Z.LargePanelReceipt A.M) : SafeAux Z A (P.primitiveLedger Z A) := by
  intro r hr
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp hr
  have h : a.job.id∈A.M.assisted := by
    rw [←P.ids,←P.executed.names]
    exact List.mem_map.mpr ⟨a,am,rfl⟩
  have eq : (LargePanelReceipt.guardPrimitive Z A a).auxiliary=
      (a.job.id,tipCount (Z.exceptionalFamily a.job.id) a.job.source.outside)::
      a.job.source.weightBill a.receipt.core :=
    congrArg (fun y=>(y,tipCount (Z.exceptionalFamily a.job.id) a.job.source.outside)::
      a.job.source.weightBill a.receipt.core) a.receipt.outside
  simp only [eq]
  constructor
  · have stock := a.job.source.outsideStock.2
    have cap := a.job.source.weight_bill_mass a.receipt.core
    change tipCount (Z.exceptionalFamily a.job.id) a.job.source.outside+
      mass (a.job.source.weightBill a.receipt.core) Prod.snd≤_
    omega
  intro e em
  rcases List.mem_cons.mp em with rfl|inside
  · exact List.mem_append_left _ (A.M.assisted_inside h)
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp inside
  have pos := (P.executed.passive_sites Z P.rates a am).mem_iff.mpr um
  exact List.mem_append_right _ (of_decide_eq_true (List.mem_filter.mp pos).2)

theorem safe_spread (Y : Z.SelectedPaidSpread A) : SafeAux Z A (Y.primitiveLedger Z A) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  let a := Y.actual.panel.row Z A Y.program i
  have perm : (Y.spreadPrimitive Z A i).auxiliary.Perm (a.invoice Z A Y.program) :=
    (both_sites_perm Z A Y.program (List.get_mem _ i)).symm.map
      (fun u=>((Y.actual.panel.f i).image u,tipCount (Z.exceptionalFamily ((spreadLabels Z A).get i)) u))
  constructor
  · exact Nat.le_trans (Nat.le_of_eq ((perm.map Prod.snd).sum_nat)) (Nat.le_trans
      (a.invoice_sum Z A Y.program).2 (by have := Nat.div_le_self p AuxiliaryJ;omega))
  intro e em
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp em)
  exact List.mem_append_left _ (((A.M.in_group _ .spread).mp (a.center u um)).1)

omit shape in
theorem SafeAux.append {L T : List (Fin (m+1+p)×PrimitiveBill (m+1+p))}
    (l : SafeAux Z A L) (t : SafeAux Z A T) : SafeAux Z A (L++T) :=
  fun r hr=>(List.mem_append.mp hr).elim (l r) (t r)

omit shape in
theorem SafeAux.nil : SafeAux Z A [] := fun _ h=>False.elim (List.not_mem_nil h)
end BHPT.SmallCore.Regular.Layout
