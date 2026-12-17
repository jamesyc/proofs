module
public import BHPT.SmallCoreExceptionalAuxiliaryCuts
public import BHPT.SmallCoreSelectedRouteLedgers
public import BHPT.SmallCoreSpreadResident

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch

private theorem mass_transpose (I : List α) (J : List β) (f : α→β→Nat) :
    mass I (fun i => mass J (f i))=mass J (fun j => mass I (fun i=>f i j)) := by
  induction I with
  | nil => change 0=mass J (fun _=>0);rw [mass_const,Nat.zero_mul]
  | cons a L ih =>
    change mass J (f a)+mass L (fun i => mass J (f i))=
      mass J (fun j=>f a j+mass L (fun i=>f i j))
    rw [mass_add,ih]

theorem mass_unique (I : List α) (nd : I.Nodup) (f : α→Nat) (q : Nat)
    (cap : ∀i∈I,f i≤q) (one : ∀ i∈I,∀ j∈I,0<f i→0<f j→i=j) : mass I f≤q := by
  induction I with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    change f a+mass L f≤q
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    by_cases e : f a=0
    · rw [e,Nat.zero_add]
      exact ih nd (fun i hi=>cap i (List.mem_cons_of_mem _ hi))
        (fun i hi j hj=>one i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    have l : mass L f≤mass L (fun _=>0) := by
      apply DegreeLedger.sum_map_le
      intro i hi
      exact Nat.le_of_not_lt (fun h => fresh ((one a List.mem_cons_self i (List.mem_cons_of_mem _ hi)
        (Nat.pos_of_ne_zero e) h).symm ▸ hi))
    rw [mass_const,Nat.zero_mul] at l
    exact Nat.le_trans (Nat.add_le_add (cap _ List.mem_cons_self) l) (Nat.le_refl _)

theorem cyclic_weighted_peak {J m w q : Nat} (enough : J≤m)
    (name : Fin m→Fin w) (inj : ∀ i k,name i=name k→i=k)
    (cost : Fin m→Fin J→Nat) (small : ∀ i j,cost i j≤q) (x : Fin w) :
    forestLoad ((List.finRange m).flatMap (fun i=>
      (List.finRange J).map (fun j=>(name (shift enough i j),cost i j)))) x≤q*J := by
  rw [forestLoad,mass_flat]
  let f (i : Fin m) (j : Fin J) := if name (shift enough i j)=x then cost i j else 0
  have eq (i : Fin m) :
      forestLoad ((List.finRange J).map (fun j=>(name (shift enough i j),cost i j))) x=
        mass (List.finRange J) (f i) := by
    rw [forestLoad,mass,List.map_map];rfl
  change mass (List.finRange m) (fun i=>forestLoad _ x)≤_
  rw [funext eq,mass_transpose]
  calc
    _ ≤ mass (List.finRange J) (fun _=>q) := by
      apply DegreeLedger.sum_map_le
      intro j _
      apply mass_unique _ (List.nodup_finRange _)
      · intro i _
        unfold f
        split
        · exact small _ _
        exact Nat.zero_le _
      · intro i _ k _ a b
        have pos (u) (h : 0<f u j) : name (shift enough u j)=x := by
          apply Classical.byContradiction
          intro ne
          simp [f,ne] at h
        exact shift_guest_injective enough j (inj _ _ ((pos i a).trans (pos k b).symm))
    _ = _ := by rw [mass_const,List.length_finRange]

variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "q₀" => (A.U.length+Z.exceptionPassive.length)
noncomputable abbrev auxiliaryPrice (rows : List (Fin w×PrimitiveBill w)) (x : Fin w) :=
  forestLoad (rows.flatMap (fun a=>a.2.auxiliary)) x

theorem cyclic_price {E : List (Edge (m+1+p))} {jp : 0<AuxiliaryJ}
    (C : Z.CyclicMenuReceipt A.M E jp) (x : Fin N) :
    auxiliaryPrice (C.primitiveLedger Z A) x≤q₀*AuxiliaryJ := by
  let label := cyclicAddress A.M
  let cost := fun i j => tipCount (Z.exceptionalFamily (label i)) (C.site i j)
  have nd : (A.M.labelList .cyclic).Nodup :=
    ((List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1.sublist A.peel.remain_sublist_native).filter _
  have inj : ∀a b,label a=label b→a=b := fun a b h => Fin.ext (nd.eq_of_getElem_eq a.isLt b.isLt h)
  have cap (i j) : cost i j≤q₀ := by
    have h : label i∈A.U := ((A.M.in_group _ .cyclic).mp (List.get_mem _ i)).1
    apply Nat.le_of_lt
    apply ((A.M.original _ h).bounds _ _).2.1
    apply C.source i h
    rw [C.listed]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  have eq (i) : (C.cyclicPrimitive Z A i).auxiliary=
      (List.finRange AuxiliaryJ).map (fun j=>(label (shift C.enoughPaid i j),cost i j)) := by
    simp only [CyclicMenuReceipt.cyclicPrimitive,C.listed,List.map_map,Function.comp_def,C.placed]
    rfl
  unfold auxiliaryPrice CyclicMenuReceipt.primitiveLedger
  rw [List.flatMap_map]
  simp only [eq]
  exact cyclic_weighted_peak C.enoughPaid label inj cost cap x

theorem single_price {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory A.M L E) (x : Fin N) (nd : L.Nodup) :
    auxiliaryPrice (S.originalBills Z A.M) x≤if x∈L then q₀ else 0 := by
  induction S with
  | nil => simp [auxiliaryPrice,SingleHistory.originalBills,forestLoad,mass]
  | @add y L E hy s kept source sub nd₁ fresh lo hi rest ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have stock := ((A.M.original y ((A.M.in_group y .single).mp hy).1).bounds s.root source).2.1
    have rem := ih nd
    by_cases e : x=y
    · subst x
      rw [ite_eq_right no] at rem
      simp only [auxiliaryPrice,SingleHistory.originalBills,s.placed,List.flatMap_cons,forestLoad,mass,
        List.singleton_append,List.map_cons,List.sum_cons,ite_true,List.mem_cons_self] at *
      omega
    · simpa only [auxiliaryPrice,SingleHistory.originalBills,s.placed,List.flatMap_cons,forestLoad,mass,
        List.singleton_append,List.map_cons,List.sum_cons,ite_eq_right (Ne.symm e),List.mem_cons,e,
        false_or,Nat.zero_add] using rem

theorem guard_price (P : Z.LargePanelReceipt A.M) (x : Fin N) :
    auxiliaryPrice (P.primitiveLedger Z A) x≤(10^10+2)*p := by
  let L := P.executed.dates
  let head := fun a : LargeStock.DatedJob Z (A:=Z.exceptionalFamily) (b:=coreBudget n R)
      (K:=10^50) (q:=q₀) (z:=A.U.length) Z.exceptionPassive Z.restLabels =>
    (a.job.id,tipCount (Z.exceptionalFamily a.job.id) a.job.source.outside)
  have ids : (L.map (fun a=>a.job.id)).Nodup := by
    rw [show L.map (fun a=>a.job.id)=A.M.assisted from P.executed.names.trans P.ids]
    exact A.M.assisted_nodup ((List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1.sublist A.peel.remain_sublist_native)
  have price : forestLoad (L.map head) x≤p := by
    suffices forestLoad (L.map head) x≤if x∈L.map (fun a=>a.job.id) then p else 0 by
      exact Nat.le_trans this (by split <;> omega)
    revert ids
    induction L with
    | nil => simp [forestLoad,mass]
    | cons a t ih =>
      intro ids
      obtain ⟨no,nd⟩ := List.nodup_cons.mp ids
      have h := ih nd
      by_cases e : x=a.job.id
      · subst x
        rw [ite_eq_right no] at h
        have stock := a.job.source.outsideStock.2
        simp only [forestLoad,mass,List.map_cons,head,List.sum_cons,List.mem_cons_self,ite_true] at h ⊢
        omega
      · simpa only [forestLoad,mass,List.map_cons,head,List.sum_cons,ite_eq_right (Ne.symm e),
          List.mem_cons,e,false_or,Nat.zero_add] using h
  have exactBill : ((P.primitiveLedger Z A).flatMap (fun a=>a.2.auxiliary)).Perm
      (L.map head ++ L.flatMap (fun a=>a.job.source.weightBill a.receipt.core)) := by
    unfold LargePanelReceipt.primitiveLedger
    rw [List.flatMap_map]
    change (L.flatMap (fun a=>(LargePanelReceipt.guardPrimitive Z A a).auxiliary)).Perm _
    clear ids price
    induction L with
    | nil => exact .nil
    | cons a tail ih =>
      have eq : (LargePanelReceipt.guardPrimitive Z A a).auxiliary=
          head a::a.job.source.weightBill a.receipt.core := by
        unfold head
        exact congrArg (fun y=>(y,tipCount (Z.exceptionalFamily a.job.id) a.job.source.outside)::
          a.job.source.weightBill a.receipt.core) a.receipt.outside
      rw [List.flatMap_cons,eq,List.map_cons,List.flatMap_cons,List.cons_append,List.cons_append]
      exact .cons _ ((ih.append_left _).trans (by
        rw [←List.append_assoc,←List.append_assoc]
        exact List.perm_append_comm.append_right _))
  have g := P.last.peakBook x
  rw [P.executed.weight_book_from_dates,forestLoad,mass_append_exact,mass_append_exact] at g
  unfold auxiliaryPrice forestLoad mass
  rw [(exactBill.map _).sum_nat,List.map_append,List.sum_append]
  unfold forestLoad mass at price
  unfold mass at g
  unfold L at *
  omega

local notation "Q" => (spreadLabels Z A)
theorem spread_price (Y : Z.SelectedPaidSpread A) (x : Fin N)
    (cols : ∀ j : Fin (List.length Q),
      (forestLoad ((Y.actual.panel.ordered Z A Y.program).flatMap (SpreadRow.invoice Z A Y.program))
        ((Q).get j):Rat)≤100*(p:Rat)+(p:Rat)/1000) :
    auxiliaryPrice (Y.primitiveLedger Z A) x≤101*p := by
  let S := Y.program
  let P := Y.actual.panel
  have eq (L : List (Fin (List.length Q))) :
      (L.flatMap (fun i=>(Y.spreadPrimitive Z A i).auxiliary)).Perm
      (L.flatMap (fun i=>(P.row Z A S i).invoice Z A S)) := by
    induction L with
    | nil => exact .nil
    | cons i tail ih =>
      exact List.Perm.append ((both_sites_perm Z A S (List.get_mem Q i)).symm.map
        (fun u=>((P.f i).image u,tipCount (Z.exceptionalFamily ((Q).get i)) u))) ih
  have perm := eq (List.finRange (List.length Q))
  unfold auxiliaryPrice SelectedPaidSpread.primitiveLedger forestLoad mass
  rw [List.flatMap_map,(perm.map _).sum_nat,←List.flatMap_map]
  change forestLoad ((P.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) x≤101*p
  by_cases xq : x∈Q
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp xq
    have l : (forestLoad ((P.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤
        101*(p:Rat) := Rat.le_trans (cols j) (by
          have pp : (0:Rat)≤(p:Rat) := by exact_mod_cast Nat.zero_le p
          grind)
    exact_mod_cast l
  have zero (l : List (Fin N×Nat)) (off : ∀a∈l,a.1∈Q) : forestLoad l x=0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ne : a.1≠x := fun e => xq (e ▸ off _ List.mem_cons_self)
      simp only [forestLoad,mass,List.map_cons,List.sum_cons,ite_eq_right ne,Nat.zero_add]
      exact ih (fun _ h => off _ (List.mem_cons_of_mem _ h))
  apply Nat.le_trans (Nat.le_of_eq (zero _ ?_)) (Nat.zero_le _)
  intro e em
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp em
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp h
  exact a.center u um

theorem aux_total (shape : p<8*A.U.length)
    (G₀ S₀ C₀ D₀ : List (Fin N×PrimitiveBill N)) (x : Fin N)
    (a : auxiliaryPrice G₀ x≤(10^10+2)*p)
    (b : auxiliaryPrice S₀ x≤q₀)
    (c : auxiliaryPrice C₀ x≤q₀*AuxiliaryJ)
    (d : auxiliaryPrice D₀ x≤101*p) :
    auxiliaryPrice (G₀++S₀++C₀++D₀) x≤10^33*A.U.length := by
  have h : Z.exceptionPassive.length=p := by simp [exceptionPassive]
  simp only [auxiliaryPrice,List.flatMap_append,forestLoad,mass_append_exact,AuxiliaryJ,h] at *
  omega

end BHPT.SmallCore.Regular.Layout
