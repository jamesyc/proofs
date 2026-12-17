module
public import BHPT.PathCaseAPredrawParents
public import BHPT.PathCaseBInventory
public import BHPT.AtomDecompAZmask

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Decomp PathCase PinMerge
variable {g K w l v n : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold (hostOrder n))

/-- The raw sampler sees only the early fixed scaffold. In particular,
the eventual installed anchor state and the selected pins are not inputs. -/
noncomputable def rawSkeletonRoster (allowed : Fin g→Fin (hostOrder n)→Bool) : LeafRoster (hostOrder n) g where
  count := W.ids.length
  guest i := (W.ids.get i).1
  parent i := X.label (W.ids.get i).1 (W.parent (W.ids.get i))
  allowed := allowed

private theorem raw_roster_get (p : Batch.Site (F:=F)→Bool) :
    (List.finRange W.ids.length).countP (fun i=>p (W.ids.get i))=W.ids.countP p := by
  have h : (List.finRange W.ids.length).map (fun i=>W.ids.get i)=W.ids := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  exact (List.countP_map (p:=p) (f:=fun i=>W.ids.get i) (l:=List.finRange W.ids.length)).symm.trans
    (congrArg (List.countP p) h)

theorem raw_skeleton_guest (allow : Fin g→Fin (hostOrder n)→Bool) (i : Fin g) :
    (S.rawSkeletonRoster X allow).guestCount i≤2 := by
  change (List.finRange W.ids.length).countP (fun k=>(W.ids.get k).1==i)≤2
  rw [raw_roster_get (fun k=>k.1==i)]
  simp only [Batch.ids,List.countP_flatMap,List.countP_map,Function.comp_def]
  have eq (j : Fin g) : (List.countP (fun (_ : Fin (F j).order)=>j==i) (W.rows j).gone)=
      if j=i then (W.rows j).gone.length else 0 := by
    by_cases u : j=i <;> simp [u]
  have h := congrArg List.sum (List.map_congr_left (l:=List.finRange g) (fun j _=>eq j))
  rw [h,AtomDecomposition.Scaffold.at_one]
  exact (W.rows i).cap

theorem raw_skeleton_parent (allow : Fin g→Fin (hostOrder n)→Bool) (y : Fin (hostOrder n)) :
    (S.rawSkeletonRoster X allow).parentCount y≤2*X.columnCap := by
  change (List.finRange W.ids.length).countP (fun k=>X.label (W.ids.get k).1 (W.parent (W.ids.get k))==y)≤_
  rw [raw_roster_get (fun k=>X.label k.1 (W.parent k)==y)]
  simp only [Batch.ids,List.countP_flatMap,List.countP_map,Function.comp_def]
  let p (i : Fin g) := (W.rows i).gone.countP
    (fun x=>X.label i (W.parent (⟨i,x⟩ : Batch.Site (F:=F)))==y)
  have row (i : Fin g) : p i≤if y∈X.occupied i then 2 else 0 := by
    by_cases b : y∈X.occupied i
    · rw [ite_eq_left b]
      exact Nat.le_trans (List.countP_le_length ..) (W.rows i).cap
    · rw [ite_eq_right b]
      unfold p
      apply Nat.le_of_eq
      rw [List.countP_eq_zero]
      intro x h
      intro eq
      have z : X.label i (W.parent ⟨i,x⟩)=y := beq_iff_eq.mp eq
      exact b (List.mem_map.mpr ⟨_,S.forced i x h,z⟩)
  have bound := DegreeLedger.sum_map_le (List.finRange g) p
    (fun i=>if y∈X.occupied i then 2 else 0) (fun i _=>row i)
  have bridge : ((List.finRange g).map (fun i=>if y∈X.occupied i then 2 else 0)).sum=
      2*(X.occupiedBy y).length := by
    rw [AtomDecomposition.Scaffold.occupiedBy,←DegreeLedger.count_eq_length_filter]
    unfold DegreeLedger.count
    induction (List.finRange g) with
    | nil => rfl
    | cons a L ih => by_cases h : y∈X.occupied a <;> simp [h,ih] <;> omega
  rw [bridge] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (X.occupied_at y))

theorem raw_skeleton_count (allow : Fin g→Fin (hostOrder n)→Bool) :
    (S.rawSkeletonRoster X allow).count≤2*g := by
  change W.ids.length≤2*g
  unfold Batch.ids
  rw [List.length_flatMap]
  simp only [List.length_map]
  have h := DegreeLedger.sum_map_le (List.finRange g) (fun i=>(W.rows i).gone.length)
    (fun _=>2) (fun i _=>(W.rows i).cap)
  rw [DegreeLedger.sum_map_const,List.length_finRange] at h
  exact h

theorem raw_skeleton_roster_agrees (I : S.D.Installed (hostOrder n))
    (labels : ∀ i x,x∈(S.D i).skeleton→I.label i x=X.label i x)
    (allow : Fin g→Fin (hostOrder n)→Bool) :
    S.predrawRoster I allow=S.rawSkeletonRoster X allow := by
  unfold predrawRoster rawSkeletonRoster
  congr 1
  funext t
  cases h : W.ids.get t with
  | mk i x =>
    have m : (⟨i,x⟩ : Batch.Site (F:=F))∈W.ids := by rw [←h]; exact List.get_mem W.ids t
    exact labels i _ (S.forced i x (W.mem_ids.mp m))

end BHPT.AtomPrep.Parity.Program
