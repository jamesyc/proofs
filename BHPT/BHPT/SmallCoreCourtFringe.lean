module
public import BHPT.SmallCoreCourtOpening

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}

namespace Court
variable (V : Z.Court spare) {E : List (Edge (m+1+p))}

variable (q : binQuota n F m D)

abbrev heads (x : Fin (m+1)) := Z.paymentHeads q x (V.skips x)
abbrev tickets (x : Fin (m+1)) := pendingAt V.frames [] (activeHost p x)
def firstRows (x : Fin (m+1)) : List (Receipt V.frames) :=
  ((V.tickets x).take (V.heads q x).length).zip (V.heads q x)
def fringeRows := (excluded F m D).flatMap (V.firstRows q)
noncomputable abbrev prepaid := Z.primaryFringeEdges q V.skips

theorem row_ids (x : Fin (m+1)) :
    (V.firstRows q x).map Prod.fst=(V.tickets x).take (V.heads q x).length :=
  List.map_fst_zip (by rw [List.length_take]; exact Nat.min_le_left _ _)

theorem enough_heads (thin : 30*β≤1) {x : Fin (m+1)} (xm : x∈excluded F m D) :
    (V.heads q x).length≤(V.tickets x).length := by
  have a := Z.payment_length_cap q xm (V.skips_distinct x) (V.skips_donor x) thin
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a (V.enough xm)) (by decide)

theorem row_heads (thin : 30*β≤1) {x : Fin (m+1)} (xm : x∈excluded F m D) :
    (V.firstRows q x).map Prod.snd=V.heads q x :=
  List.map_snd_zip (by rw [List.length_take,Nat.min_eq_left (V.enough_heads q thin xm)]; exact Nat.le_refl _)

theorem range_row {x : Fin (m+1)} {a : Receipt V.frames}
    (h : a∈V.firstRows q x) : tailOf V.frames a.1=activeHost p x ∧ a.2∈V.heads q x := by
  have z := List.of_mem_zip h
  have tx : a.1∈V.tickets x := (List.take_sublist _ _).subset z.1
  exact ⟨(pending_at_exact _ _ _ _|>.mp tx).2,z.2⟩

theorem fringe_ids : ((V.fringeRows q).map Prod.fst).Nodup := by
  rw [fringeRows,List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    rw [V.row_ids]
    exact (List.take_sublist _ _).nodup (((List.nodup_finRange _).filter _).filter _)
  · have nd : (excluded F m D).Nodup := (List.nodup_finRange _).filter _
    apply nd.imp
    intro x y ne a am b bm eq
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp am
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp bm
    have h := (V.range_row q rm).1.symm.trans
      ((congrArg (tailOf V.frames) eq).trans (V.range_row q sm).1)
    exact ne (Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) h))

theorem indexed_unique {α β : Type} {L : List α} {f : α→β} (nd : (L.map f).Nodup)
    {a b : α} (ha : a∈L) (hb : b∈L) (eq : f a=f b) : a=b := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
  have same : i=j := nd.eq_of_getElem_eq (by simpa using hi) (by simpa using hj)
    (by rw [List.getElem_map,List.getElem_map,eq])
  subst j; rfl

theorem same_head (thin : 30*β≤1) {a b : Receipt V.frames}
    (ha : a∈V.fringeRows q) (hb : b∈V.fringeRows q)
    (tail : tailOf V.frames a.1=tailOf V.frames b.1) (same : a.2=b.2) : a=b := by
  obtain ⟨x,xm,r⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,_,s⟩ := List.mem_flatMap.mp hb
  have h := (V.range_row q r).1.symm.trans (tail.trans (V.range_row q s).1)
  have eq : x=y := Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) h)
  subst y
  exact indexed_unique (f:=Prod.snd) (by rw [V.row_heads q thin xm];exact Z.payment_heads_nodup _ _ _) r s same

theorem same_guest {a b : Receipt V.frames}
    (ha : a∈V.fringeRows q) (hb : b∈V.fringeRows q)
    (guest : (copies V.frames).left a.1=(copies V.frames).left b.1) :
    tailOf V.frames a.1=tailOf V.frames b.1 := by
  obtain ⟨x,xm,r⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,ym,s⟩ := List.mem_flatMap.mp hb
  obtain ⟨i,ix,_⟩ := V.find xm _ (V.pivot_entry _ (V.range_row q r).1)
  have here := V.pivot_entry _ (V.range_row q s).1
  rw [←guest] at here
  obtain ⟨_,iy,_⟩ := V.find ym _ here
  exact (V.range_row q r).1.trans
    ((congrArg (activeHost p) (ix.symm.trans iy)).trans (V.range_row q s).1.symm)

theorem fringe_names (thin : 30*β≤1) :
    ((V.fringeRows q).map (receiptName V.frames)).Nodup := by
  have nd : (V.fringeRows q).Nodup := List.Pairwise.of_map Prod.fst
    (fun _ _ ne eq => ne (congrArg Prod.fst eq)) (V.fringe_ids q)
  apply List.pairwise_map.mpr
  apply nd.imp_of_mem
  intro a b am bm ne eq
  obtain ⟨x,xm,r⟩ := List.mem_flatMap.mp am
  obtain ⟨y,ym,s⟩ := List.mem_flatMap.mp bm
  obtain ⟨pa,ah⟩ := V.range_row q r
  obtain ⟨pb,bh⟩ := V.range_row q s
  obtain ⟨_,inject⟩ := Z.primary_payment_names q V.skips V.skips_donor [] (by simp)
  rw [receiptName,receiptName,pa,pb] at eq
  have names := inject (a:=⟨⟨x,xm⟩,⟨a.2,ah⟩⟩) (b:=⟨⟨y,ym⟩,⟨b.2,bh⟩⟩) eq
  have key : x=y := congrArg (fun z => z.1.val) names
  have head : a.2=b.2 := congrArg (fun z => z.2.val) names
  exact ne (V.same_head q thin am bm (by rw [pa,pb,key]) head)

theorem fringe_ledger (thin : 30*β≤1) :
    ((V.fringeRows q).map (receiptName V.frames)).Perm ((V.prepaid q).map Subtype.val) := by
  have nd : (V.prepaid q).Nodup := (Edge.graphComplete _).nodup.filter _
  apply (List.perm_ext_iff_of_nodup (V.fringe_names q thin)
      (List.pairwise_map.mpr (nd.imp (fun ne eq => ne (Subtype.ext eq))))).mpr
  intro z
  constructor
  · intro hit
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp hit
    obtain ⟨x,xm,r⟩ := List.mem_flatMap.mp am
    obtain ⟨pa,ah⟩ := V.range_row q r
    have ne := (Z.payment_heads_valid q xm (V.skips_donor _) ah).2.1.symm
    rw [receiptName,pa]
    exact List.mem_map.mpr ⟨Edge.ofDistinct _ _ ne,
      (Z.mem_primaryFringeEdges q V.skips _).mpr ⟨x,xm,a.2,ah,Leaf.name_ofDistinct ne⟩,
      Leaf.name_ofDistinct ne⟩
  · intro hit
    obtain ⟨d,dm,rfl⟩ := List.mem_map.mp hit
    obtain ⟨x,xm,y,ym,eq⟩ := (Z.mem_primaryFringeEdges q V.skips _).mp dm
    have hh : y∈(V.firstRows q x).map Prod.snd := by rw [V.row_heads q thin xm]; exact ym
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp hh
    refine List.mem_map.mpr ⟨a,List.mem_flatMap.mpr ⟨x,xm,am⟩,?_⟩
    rw [receiptName,(V.range_row q am).1,eq]

theorem stage (A : V.Opening E) (thin : 30*β≤1) :
    StageStock V.frames (E++V.prepaid q) (V.fringeRows q) := by
  refine ⟨Z.primary_fringe_fresh q E V.skips V.skips_donor A.clean (V.skip_old A),
    V.fringe_ids q,fun _ ha _ hb eq => V.same_head q thin ha hb (V.same_guest q ha hb eq),
    V.fringe_names q thin,?_,?_,?_⟩
  · intro a am
    rw [List.map_append]
    exact List.mem_append_right _ ((V.fringe_ledger q thin).mem_iff.mp (List.mem_map_of_mem am))
  · intro a am
    obtain ⟨x,xm,r⟩ := List.mem_flatMap.mp am
    obtain ⟨h,g⟩ := V.range_row q r
    exact V.fringe_free q xm (V.pivot_entry _ h) g
  · intro a am
    obtain ⟨x,xm,r⟩ := List.mem_flatMap.mp am
    obtain ⟨h,g⟩ := V.range_row q r
    rw [h]
    exact Graph.adj_complete.mpr (Z.payment_heads_valid q xm (V.skips_donor _) g).2.1.symm

end Court
end BHPT.SmallCore.Regular.Layout
