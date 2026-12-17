module
public import BHPT.SmallCoreOrdinaryReconstruct
public import BHPT.SmallCoreRegularOriginalInventory

@[expose] public section

/-!
A receipt keeps the *original* guest labels and actual images.  It is
insensitive to the order in which the physical rows have been paid.
In particular it can be combined across the donor and primary schedules
without identifying distinct guests having the same size or shape.
-/
namespace BHPT.SmallCore.Regular

def TreeBill (T : Tree) (f : Edge.Embedding T.order w) : List (Orientation.Arc w) :=
  T.graph.edges.map fun e => (Edge.map f e).val

def Realizes (T : Tree) (A : List (Orientation.Arc w)) : Prop :=
  ∃ f : Edge.Embedding T.order w,TreeBill T f=A

def NamedRoster (F : Family g) (L : List (Fin g)) (A : List (Orientation.Arc w)) : Prop :=
  ∃ bill : Fin g→List (Orientation.Arc w),
    (∀ i∈L,Realizes (F i) (bill i)) ∧ (L.flatMap bill).Perm A

theorem TreeBill.length (T : Tree) (f : Edge.Embedding T.order w) :
    (TreeBill T f).length=T.size := List.length_map _

theorem occurrence_bill {F : Family g} (f : (i : Fin g)→Edge.Embedding (F i).order w) :
    (Leaf.occurrences F).map (fun a => (Edge.map (f a.1) a.2).val)=
      (List.finRange g).flatMap (fun i => TreeBill (F i) (f i)) := by
  unfold Leaf.occurrences TreeBill
  rw [List.map_flatMap]
  simp only [List.map_map,Function.comp_def]

namespace NamedRoster

variable {F : Family g} {L M : List (Fin g)} {A B : List (Orientation.Arc w)}

theorem pay_length (D : NamedRoster F L A) : A.length=mass L (sizes F) := by
  obtain ⟨b,ok,r⟩ := D
  rw [←r.length_eq,List.length_flatMap]
  unfold mass
  congr 1
  apply List.map_congr_left
  intro i im
  obtain ⟨f,e⟩ := ok i im
  exact e ▸ TreeBill.length _ f

theorem permute (D : NamedRoster F L A) (names : L.Perm M) (edges : A.Perm B) :
    NamedRoster F M B := by
  obtain ⟨b,ok,r⟩ := D
  exact ⟨b,fun i im => ok i (names.mem_iff.mpr im),
    (names.symm.flatMap_right b).trans (r.trans edges)⟩

theorem append (D : NamedRoster F L A) (E : NamedRoster F M B) (nd : (L++M).Nodup) :
    NamedRoster F (L++M) (A++B) := by
  obtain ⟨b,ok,p⟩ := D
  obtain ⟨c,h,q⟩ := E
  let a i := if i∈L then b i else c i
  have sep := (List.nodup_append.mp nd).2.2
  have left : ∀ i∈L,a i=b i := fun _ hi => ite_eq_left hi
  have right : ∀ i∈M,a i=c i := fun i hi => ite_eq_right (fun im => sep i im i hi rfl)
  refine ⟨a,?_,?_⟩
  · intro i im
    rcases List.mem_append.mp im with hl|hr
    · rw [left i hl]; exact ok i hl
    · rw [right i hr]; exact h i hr
  · have l : L.flatMap a=L.flatMap b := by
      simp only [List.flatMap_def,List.map_congr_left left]
    have r : M.flatMap a=M.flatMap c := by
      simp only [List.flatMap_def,List.map_congr_left right]
    rw [List.flatMap_append,l,r]
    exact p.append q

theorem of_blocks {α : Type} {xs : List α} (names : α→List (Fin g))
    (bill : α→List (Orientation.Arc w)) (nd : (xs.flatMap names).Nodup)
    (ok : ∀ i∈xs,NamedRoster F (names i) (bill i)) :
    NamedRoster F (xs.flatMap names) (xs.flatMap bill) := by
  induction xs with
  | nil => exact ⟨fun _ => [],fun _ h => False.elim (List.not_mem_nil h),.rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons] at nd
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (ok x List.mem_cons_self).append
      (ih (List.nodup_append.mp nd).2.1 (fun i m => ok i (List.mem_cons_of_mem _ m))) nd

theorem of_block {b : Nat} (len : L.length=b) (nd : L.Nodup)
    (f : (i : Fin b)→Edge.Embedding (BlockClass.originalBlock F L len i).order w) :
    NamedRoster F L ((Leaf.occurrences (BlockClass.originalBlock F L len)).map
      fun a => (Edge.map (f a.1) a.2).val) := by
  classical
  subst b
  rw [occurrence_bill]
  have enum : (List.finRange L.length).map L.get=L := by
    simpa only [List.finRange,List.map_ofFn,Function.comp_def] using
      (show List.ofFn L.get=L from List.ofFn_getElem)
  let localBill (i : Fin L.length) := TreeBill (F (L.get i)) (f i)
  let name (x : Fin g) := if h : x∈L then localBill (Classical.choose (List.mem_iff_get.mp h)) else []
  have getBill (i : Fin L.length) : name (L.get i)=localBill i := by
    have h := List.get_mem L i
    unfold name
    rw [dite_eq_left h,onNames_get_inj nd (Classical.choose_spec (List.mem_iff_get.mp h))]
  refine ⟨name,?_,?_⟩
  · intro x xm
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp xm
    rw [getBill]
    exact ⟨f i,rfl⟩
  · have t := congrArg (fun M : List (Fin g) => M.flatMap name) enum
    simp only [List.flatMap_map,getBill] at t
    exact List.Perm.of_eq t.symm

theorem from_edges (f : (i : Fin g)→Edge.Embedding (F i).order w)
    (E : List (Edge w))
    (eq : (List.finRange g).flatMap (fun i => (F i).graph.edges.map (Edge.map (f i)))=E) :
    NamedRoster F (List.finRange g) (E.map Subtype.val) := by
  refine ⟨fun i => TreeBill (F i) (f i),fun i _ => ⟨f i,rfl⟩,?_⟩
  subst E
  rw [List.map_flatMap]
  simp only [TreeBill,List.map_map,Function.comp_def]
  exact .rfl

theorem append_families {G : Family k} (D : NamedRoster F (List.finRange g) A)
    (E : NamedRoster G (List.finRange k) B) :
    NamedRoster (Family.append F G) (List.finRange (g+k)) (A++B) := by
  obtain ⟨b,ok,p⟩ := D
  obtain ⟨c,h,q⟩ := E
  let a : Fin (g+k)→List (Orientation.Arc w) := Fin.addCases b c
  refine ⟨a,?_,?_⟩
  · intro i _
    induction i using Fin.addCases with
    | left i => simpa only [append_left_cell,a,Fin.addCases_left] using ok i (List.mem_finRange _)
    | right i => simpa only [append_right_cell,a,Fin.addCases_right] using h i (List.mem_finRange _)
  · have left : (List.finRange (g+k)).map a=(List.finRange g).map b++(List.finRange k).map c := by
      simp only [List.finRange,List.map_ofFn,Function.comp_def]
      rw [List.ofFn_add]
      have h : ∀ i : Fin g, a (Fin.castLE (Nat.le_add_right g k) i)=b i :=
        fun i => by change Fin.addCases b c (Fin.castAdd k i)=b i; simp
      simp only [h]
      simp only [a,Fin.addCases_right]
    rw [List.flatMap_def,left,List.flatten_append]
    exact p.append q

theorem to_packing {n : Nat} (size : w=hostOrder n) (D : NamedRoster F (List.finRange g) A)
    (nd : A.Nodup) : Nonempty (Packing n F) := by
  subst w
  classical
  obtain ⟨bill,ok,pr⟩ := D
  let f i := Classical.choose (ok i (List.mem_finRange _))
  have realiz : (fun i => TreeBill (F i) (f i))=bill :=
    funext fun i => Classical.choose_spec (ok i (List.mem_finRange _))
  have paid : ((paidEdges F f).map Subtype.val).Nodup := by
    rw [←Leaf.map_occurrences,List.map_map]
    change ((Leaf.occurrences F).map (fun a => (Edge.map (f a.1) a.2).val)).Nodup
    rw [occurrence_bill,realiz]
    exact pr.nodup_iff.mpr nd
  exact ⟨⟨f,(List.pairwise_map.mp paid).imp (fun h he => h (congrArg Subtype.val he))⟩⟩

end NamedRoster
end BHPT.SmallCore.Regular
