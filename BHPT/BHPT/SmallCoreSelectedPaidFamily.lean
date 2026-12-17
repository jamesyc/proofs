module
public import BHPT.SmallCoreSelectedWholeLedger
public import BHPT.SmallCoreSelectedFinalFrames

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSpread ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape) (N : Z.NamedSelectedPrefix A)

namespace NamedSelectedPrefix
theorem row_stamp (i : Fin A.U.length) :
    ∃ a : PrimitiveBill (m+1+p), (A.U.get i,a)∈N.ledger ∧
      Nonempty (Z.SelectedStamp A (A.U.get i) (List.get_mem _ _) a) := by
  have listed := N.names.mem_iff.mpr (List.get_mem A.U i)
  obtain ⟨a,am,eq⟩ := List.mem_map.mp listed
  have pair : a=(A.U.get i,a.2) := Prod.ext eq rfl
  have mem : (A.U.get i,a.2)∈N.ledger := pair ▸ am
  exact ⟨a.2,mem,N.stamps _ mem (List.get_mem _ _)⟩

noncomputable def literal (i : Fin A.U.length) := Classical.choose (N.row_stamp Z A i)

theorem literal_mem (i : Fin A.U.length) :
    (A.U.get i,N.literal Z A i)∈N.ledger :=
  (Classical.choose_spec (N.row_stamp Z A i)).1

noncomputable def reading (i : Fin A.U.length) : Z.SelectedStamp A (A.U.get i) (List.get_mem _ _) (N.literal Z A i) :=
  Classical.choice (Classical.choose_spec (N.row_stamp Z A i)).2

noncomputable def family : Z.SelectedInputFamily A where
  row := fun i=>(N.reading Z A i).input
  heavy := fun i=>Classical.choose (A.classes (A.U.get i) (List.get_mem _ _))
  exactClass := fun i u h=>Classical.choose_spec (A.classes (A.U.get i) (List.get_mem _ _)) u
    ((N.reading Z A i).input.source h)
  passiveHeads := fun i=>(N.reading Z A i).passive
  donorAncestors := fun i=>(N.reading Z A i).donor
  visibleAux := fun i=>(N.reading Z A i).visible

theorem primitive_row (i : Fin A.U.length) :
    ((N.family Z A).row i).primitive=N.literal Z A i :=
  (N.reading Z A i).named

theorem aux_on_panel (i : Fin A.U.length) :
    ∀ u∈((N.family Z A).row i).date.aux,((N.family Z A).row i).core.image u∈A.U++Z.exceptionPassive :=
  (N.reading Z A i).aux

theorem primitive_order :
    ((List.finRange A.U.length).map (fun i=>(A.U.get i,((N.family Z A).row i).primitive))).Perm N.ledger := by
  have nd : A.U.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1.sublist A.peel.remain_sublist_native
  have ord : (List.finRange A.U.length).map A.U.get=A.U := by
    apply List.ext_getElem <;> simp
  let C := (List.finRange A.U.length).map (fun i=>(A.U.get i,((N.family Z A).row i).primitive))
  have heads : (C.map Prod.fst)=A.U := by
    simpa only [C,List.map_map,Function.comp_def] using ord
  have ndC : C.Nodup := List.Pairwise.of_map Prod.fst
    (fun _ _ h e=>h (congrArg Prod.fst e)) (heads.symm ▸ nd)
  have ndL : (N.ledger.map Prod.fst).Nodup := N.names.nodup_iff.mpr nd
  have sub : C⊆N.ledger := by
    intro p pm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp pm
    rw [N.primitive_row]
    exact N.literal_mem Z A i
  apply (List.perm_ext_iff_of_nodup ndC
    (List.Pairwise.of_map Prod.fst (fun _ _ h e=>h (congrArg Prod.fst e)) ndL)).mpr
  intro p
  refine ⟨fun h=>sub h,?_⟩
  intro h
  have first : p.1∈C.map Prod.fst := heads.symm ▸ N.names.mem_iff.mp (List.mem_map.mpr ⟨p,h,rfl⟩)
  obtain ⟨q,qm,eq⟩ := List.mem_map.mp first
  have equal : q=p := by
    obtain ⟨i,hi⟩ := List.get_of_mem (sub qm)
    obtain ⟨j,hj⟩ := List.get_of_mem h
    have cmp : (N.ledger.map Prod.fst)[i.val]'(by simp)=(N.ledger.map Prod.fst)[j.val]'(by simp) := by
      simpa only [List.getElem_map,←List.get_eq_getElem,hi,hj] using eq
    have same : i=j := Fin.ext (ndL.eq_of_getElem_eq _ _ cmp)
    exact hi.symm.trans (same ▸ hj)
  exact equal ▸ qm

theorem family_invoice :
    N.after.Perm (A.peelPaid++(List.finRange A.U.length).flatMap (fun i=>((N.family Z A).row i).primitive.all)) := by
  have reorder := ((N.primitive_order Z A).map (fun p=>p.2.all)).flatten
  have bills :
      ((List.finRange A.U.length).flatMap (fun i=>((N.family Z A).row i).primitive.all)).Perm
        (N.ledger.flatMap (fun p=>p.2.all)) := by
    simpa only [List.flatMap_def,List.map_map,Function.comp_def] using reorder
  exact N.invoice.trans (bills.symm.append_left _)

end NamedSelectedPrefix
end BHPT.SmallCore.Regular.Layout
