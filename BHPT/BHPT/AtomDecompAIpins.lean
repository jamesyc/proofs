module
public import BHPT.AtomDecompAIseats

@[expose] public section

/-! The greedy per-guest pin quota counts exactly the original
free-pin positions. Sorting and the reversed history of the actual
roster do not change it. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Decomp Binary Nibble PinMerge
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (A : U.Scaffold v)

theorem same_counts {α : Type} {L J : List α} (e : L.Perm J) (f : α→Nat) :
    (L.map f).sum=(J.map f).sum := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap a b L => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ s t => exact s.trans t

theorem at_one (i : Fin g) (f : Fin g→Nat) :
    ((List.finRange g).map fun j => if j=i then f j else 0).sum=f i := by
  rw [Tariff.masked]
  have sub : ((List.finRange g).filter fun j => decide (j=i)).Perm [i] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun j => by simp only [List.mem_filter,List.mem_finRange,decide_eq_true_eq,
        true_and,List.mem_singleton])
  rw [same_counts sub,List.map_singleton,List.sum_singleton]

theorem quota (i : Fin g) : guestPinLoad A.hub i=((U i).hubs.flatMap (U i).pins).length := by
  let f := fun t : HubRequest g => if t.1=i then t.2 else 0
  let pos := fun s : FamilyAnchorSite F => f (U.request s)
  have eq : ((U.heavyFirst.map U.request).map f).sum=guestPinLoad A.hub i := by
    rw [A.hub_names,List.map_map,List.map_reverse,List.sum_reverse_nat]
    rfl
  rw [←eq,List.map_map]
  change (U.heavyFirst.map pos).sum=_
  rw [same_counts U.heavy_first_perm,hubSites,gatherSites,Tariff.nested]
  refine Eq.trans ?_ (at_one i (fun j => ((U j).hubs.flatMap (U j).pins).length))
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [List.map_map]
  by_cases e : j=i
  · subst j
    simp only [pos,f,Function.comp_def,request,ite_true,List.length_flatMap]
  simp only [pos,f,Function.comp_def,request,ite_eq_right e,DegreeLedger.sum_map_const,
    Nat.zero_mul]

theorem seat_count (fresh : D.Sound) (same : D.Recrop U) (i : Fin g) :
    (U i).skeleton.length+guestPinLoad A.hub i+(U i).newOrder.length+
      (D.seats i).length+(D i).terminal.length=(F i).order := by
  have c := (D.seats_all fresh i).length_eq
  rw [List.length_append,List.length_append,same.anchors i,AnchorTopology.anchors,
    AnchorTopology.old,List.length_append,List.length_append,List.length_finRange] at c
  rwa [A.quota i]

theorem pack_count {n : Nat} (fresh : D.Sound) (same : D.Recrop U)
    (size : ∀ i,(F i).order≤n+1) (i : Fin g) :
    guestPinLoad A.hub i+(D.seats i).length+(D i).terminal.length≤n+1 := by
  have l := A.seat_count fresh same i
  have k := size i
  omega

theorem pack_count_used {n : Nat} (fresh : D.Sound) (same : D.Recrop U)
    (size : ∀ i,(F i).order≤n+1) (i : Fin g)
    (used : 0<(U i).skeleton.length+(U i).newOrder.length) :
    guestPinLoad A.hub i+(D.seats i).length+(D i).terminal.length≤n := by
  have l := A.seat_count fresh same i
  have k := size i
  omega

end BHPT.AtomPrep.AtomDecomposition.Scaffold
