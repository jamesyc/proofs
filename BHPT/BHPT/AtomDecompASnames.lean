module
public import BHPT.AtomDecompARgoal
public import BHPT.AtomDecompMpay
public import BHPT.AtomDecompHmargin

@[expose] public section

/-! Canonical terminal IDs, fixed on the original tree names
before assigning a parent image. Their order is the exact order
used by Leaf.requests, not just an equal-cardinality substitute. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble TerminalMoments PinMerge Decomp
variable {g K v : Nat} {F : Family g} (D : AtomDecomposition F K)

def pending (i : Fin g) :=
  (List.finRange (F i).order).filter fun x => decide (x∈(D i).terminal)

def idList : List (Site F) :=
  (List.finRange g).flatMap fun i => (D.pending i).map (Sigma.mk i)

abbrev LeafID := Fin D.idList.length

abbrev leafAt (u : D.LeafID) : Site F := D.idList.get u

def treeOf (u : D.LeafID) := (D.leafAt u).1

def parentOf (u : D.LeafID) := (D (D.treeOf u)).parent (D.leafAt u).2

theorem pending_mem {i x} : x∈D.pending i ↔ x∈(D i).terminal := by
  simp [pending]

theorem pending_perm (ok : D.Sound) (i) : (D.pending i).Perm (D i).terminal := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (ok i).terminalsDistinct).mpr
  exact fun _ => D.pending_mem

theorem idList_mem {i x} : (⟨i,x⟩ : Site F)∈D.idList ↔ x∈(D i).terminal := by
  constructor
  · intro m
    obtain ⟨j,_,n⟩ := List.mem_flatMap.mp m
    obtain ⟨y,h,e⟩ := List.mem_map.mp n
    cases e
    exact D.pending_mem.mp h
  · intro m
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨x,D.pending_mem.mpr m,rfl⟩⟩

theorem chosen (u : D.LeafID) : (D.leafAt u).2∈(D (D.treeOf u)).terminal :=
  D.idList_mem.mp (List.get_mem _ _)

theorem idList_distinct : D.idList.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun x y ne e => by cases e;exact ne rfl)
      ((List.nodup_finRange _).filter _)
  exact (List.nodup_finRange g).imp (fun {i j} ne x hx y hy eq => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst eq))

theorem idList_length (ok : D.Sound) :
    D.idList.length = Series (fun i => (D i).terminal.length) := by
  have k (i) := (D.pending_perm ok i).length_eq
  simp only [idList,List.length_flatMap,List.length_map,List.finRange,List.map_ofFn,
    Function.comp_def,k,Series]

theorem idList_axis {α : Type} (f : Site F→α) :
    (List.finRange D.idList.length).map (fun u => f (D.leafAt u))=D.idList.map f := by
  have q := congrArg (List.map f) (List.ofFn_getElem (xs := D.idList))
  rw [List.finRange,List.map_ofFn]
  rw [List.map_ofFn] at q
  exact q

theorem row_exact (i : Fin g) :
    (D.idList.filter (fun p => decide (p.1=i))).Perm ((D.pending i).map (Sigma.mk i)) := by
  apply (List.perm_ext_iff_of_nodup (D.idList_distinct.filter _)
    (List.Pairwise.map _ (fun x y ne e => by cases e;exact ne rfl)
      ((List.nodup_finRange _).filter _))).mpr
  rintro ⟨j,x⟩
  constructor
  · intro h
    obtain ⟨m,t⟩ := List.mem_filter.mp h
    have e : j=i := of_decide_eq_true t
    subst j
    exact List.mem_map.mpr ⟨x,D.pending_mem.mpr (D.idList_mem.mp m),rfl⟩
  intro h
  obtain ⟨a,m,e⟩ := List.mem_map.mp h
  cases e
  exact List.mem_filter.mpr ⟨D.idList_mem.mpr (D.pending_mem.mp m),decide_eq_true rfl⟩

end BHPT.AtomPrep.AtomDecomposition
