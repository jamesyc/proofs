module
public import Std

@[expose] public section

/-! All small actual host sets. We use the sublists of finRange:
unlike the product of k unconditioned choices, this price has
entropy O(k log(v/k)) when k is a fixed small fraction of v. -/
namespace BHPT.AtomPrep.SmallMenu
variable {α : Type} {v k : Nat}

def choose : List α→List (List α)
  | [] => [[]]
  | x::U => choose U ++ (choose U).map (List.cons x)

theorem chosen (U Y : List α) : Y∈choose U ↔ Y.Sublist U := by
  induction U generalizing Y with
  | nil => simp [choose]
  | cons x U ih =>
    simp only [choose,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    exact or_congr Iff.rfl ⟨fun ⟨t,h,e⟩ => ⟨t,e.symm,h⟩,fun ⟨t,e,h⟩ => ⟨t,h,e.symm⟩⟩

theorem distinct {U : List α} (h : U.Nodup) : (choose U).Nodup := by
  induction U with
  | nil => simp [choose]
  | cons x U ih =>
    obtain ⟨off,n⟩ := List.nodup_cons.mp h
    rw [choose]
    refine List.nodup_append.mpr ⟨ih n,
        List.Pairwise.map (List.cons x) (fun _ _ ne eq => ne (List.cons.inj eq).2) (ih n),?_⟩
    intro a ha b hb eq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    subst a
    exact off (((chosen U _).mp ha).subset (List.mem_cons_self ..))

def hosts (v k : Nat) : List (List (Fin v)) :=
  (choose (List.finRange v)).filter (fun L => decide (L.length≤k))

theorem hosts_nodup (v k : Nat) : (hosts v k).Nodup :=
  (distinct (List.nodup_finRange _)).filter _

theorem mem {Y : List (Fin v)} :
    Y∈hosts v k ↔ Y.Sublist (List.finRange v) ∧ Y.length≤k := by
  rw [hosts,List.mem_filter,chosen,decide_eq_true_eq]

theorem nodup {Y : List (Fin v)} (m : Y∈hosts v k) : Y.Nodup :=
  (mem.mp m).1.nodup (List.nodup_finRange _)

theorem small {Y : List (Fin v)} (m : Y∈hosts v k) : Y.length≤k := (mem.mp m).2

theorem include_filter (q : Fin v→Bool)
    (h : ((List.finRange v).filter q).length≤k) : (List.finRange v).filter q∈hosts v k :=
  mem.mpr ⟨List.filter_sublist,h⟩

/-- Even a dynamically chosen list with repetitions has a canonical
representative. The natural width here is its number of distinct
hosts; bounding input length is sufficient but not required. -/
def canonical (Y : List (Fin v)) := (List.finRange v).filter (fun x => decide (x∈Y))

theorem same {Y : List (Fin v)} {x} : x∈canonical Y ↔ x∈Y := by
  simp [canonical]

theorem canonical_le (Y : List (Fin v)) : (canonical Y).length≤Y.length :=
  List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _)
    (fun _ m => same.mp m)

theorem covers (Y : List (Fin v)) (b : Y.length≤k) : canonical Y∈hosts v k :=
  include_filter _ (Nat.le_trans (canonical_le Y) b)

theorem all_shapes (Y : List (Fin v)) (b : Y.Nodup) (h : Y.length≤k) :
    ∃ Z∈hosts v k,Z.Perm Y :=
  ⟨_,covers _ h,(List.perm_ext_iff_of_nodup (nodup (covers _ h)) b).mpr (fun _ => same)⟩

end BHPT.AtomPrep.SmallMenu
