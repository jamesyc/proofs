module
public import BHPT.SmallCoreWholePairInvoice

@[expose] public section

/-! Count the actual regular residual exactly once by ordered
block-pair cells and independently check all physical addresses. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native BipartiteCopies.Prescribed ComplementaryFlow

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def physicalCross (e : Edge Z.l) (xy : Fin (width n R)×Fin (width n R)) : Edge (m+1+p) :=
  Edge.ofDistinct ((Z.regLoc e.low).toFun xy.1) ((Z.regLoc e.high).toFun xy.2)
    (fun eq => e.low_ne_high (Z.reg_addr_pairwise eq))

theorem physicalCross_key (e : Edge Z.l) (xy : Fin (width n R)×Fin (width n R)) :
    (Z.physicalCross e xy).val=Orientation.name ((Z.regLoc e.low).toFun xy.1,(Z.regLoc e.high).toFun xy.2) := by
  unfold physicalCross
  rw [Leaf.name_ofDistinct]

theorem physicalCross_injective {e f : Edge Z.l} {xy zw : Fin (width n R)×Fin (width n R)}
    (h : Z.physicalCross e xy=Z.physicalCross f zw) : e=f ∧ xy=zw := by
  have names := congrArg Subtype.val h
  rw [Z.physicalCross_key,Z.physicalCross_key] at names
  rcases Leaf.sorted_name_inj names with same|rev
  · have lows := Z.reg_addr_pairwise same.1
    have highs := Z.reg_addr_pairwise same.2
    have eq : e=f := Subtype.ext (Prod.ext lows highs)
    subst f
    exact ⟨rfl,Prod.ext ((Z.regLoc e.low).injective same.1) ((Z.regLoc e.high).injective same.2)⟩
  · have lows := Z.reg_addr_pairwise rev.1
    have highs := Z.reg_addr_pairwise rev.2
    have ee := e.property
    have ff := f.property
    change e.low.val<e.high.val at ee
    change f.low.val<f.high.val at ff
    rw [lows,highs] at ee
    omega

noncomputable def actualCells (H : Graph (m+1+p)) (e : Edge Z.l) :
    List (Fin (width n R)×Fin (width n R)) :=
  (List.finRange (width n R)).flatMap (fun y =>
    (palette (Z.pairAvailable H e.low e.high) y).map (fun x => (x,y)))

theorem mem_actual_cells {H : Graph (m+1+p)} {e : Edge Z.l}
    {x y : Fin (width n R)} : (x,y)∈Z.actualCells H e ↔ Z.pairAvailable H e.low e.high x y := by
  constructor
  · intro h
    obtain ⟨a,am,bm⟩ := List.mem_flatMap.mp h
    obtain ⟨b,byes,eq⟩ := List.mem_map.mp bm
    cases eq
    exact (palette_mem _).mp byes
  · intro h
    exact List.mem_flatMap.mpr ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨x,(palette_mem _).mpr h,rfl⟩⟩

theorem cells_once (H : Graph (m+1+p)) (e : Edge Z.l) : (Z.actualCells H e).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun y _ => List.Pairwise.map _ (fun _ _ ne eq => ne (congrArg Prod.fst eq))
    ((List.nodup_finRange _).filter _),?_⟩
  apply (List.nodup_finRange _).imp
  intro x y ne a am b bm eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp am
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp bm
  exact ne (congrArg Prod.snd eq)

theorem cells_length (H : Graph (m+1+p)) (e : Edge Z.l) :
    (Z.actualCells H e).length=mass (List.finRange (width n R))
      (fun y => (palette (Z.pairAvailable H e.low e.high) y).length) := by
  unfold actualCells mass
  rw [List.length_flatMap]
  simp only [List.length_map]

noncomputable def realizedCross (H : Graph (m+1+p)) : List (Edge (m+1+p)) :=
  (withoutCycle Z.l).edges.flatMap (fun e => (Z.actualCells H e).map (Z.physicalCross e))

theorem cross_once (H : Graph (m+1+p)) : (Z.realizedCross H).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun e _ => List.Pairwise.map _ (fun _ _ ne eq => ne (Z.physicalCross_injective eq).2)
    (Z.cells_once H e),?_⟩
  apply (withoutCycle Z.l).nodup.imp
  intro e f ne a am b bm eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp am
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp bm
  exact ne (Z.physicalCross_injective eq).1

theorem cross_available (H : Graph (m+1+p)) :
    Z.realizedCross H⊆H.edges := by
  intro a am
  obtain ⟨e,em,q⟩ := List.mem_flatMap.mp am
  obtain ⟨xy,u,rfl⟩ := List.mem_map.mp q
  have ok := (Z.mem_actual_cells (H:=H)).mp u
  let ne := H.adj_ne ok
  exact H.mem_edge_of_adj ne ok

theorem cross_complete (H : Graph (m+1+p))
    (available : ∀ e∈H.edges,Z.noncycleRegular e.low e.high) :
    (Z.realizedCross H).Perm H.edges := by
  apply (List.perm_ext_iff_of_nodup (Z.cross_once H) H.nodup).mpr
  intro e
  refine ⟨fun h => Z.cross_available H h,?_⟩
  intro em
  obtain ⟨i,j,x,y,hx,hy,hij,pr,su⟩ := available e em
  let a := Edge.ofDistinct i j hij
  have ends : (a.low=i ∧ a.high=j) ∨ (a.high=i ∧ a.low=j) := by
    unfold a Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have an : a∈(withoutCycle Z.l).edges := (without_cycle_mem _).mpr (fun h =>
    (cycle_partner ends h).elim pr su)
  have ok : H.Adj ((Z.regLoc i).toFun x) ((Z.regLoc j).toFun y) :=
    hx.symm ▸ hy.symm ▸ ⟨e,em,.inl ⟨rfl,rfl⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨a,an,?_⟩
  rcases ends with h | h
  · let w := (x,y)
    have wx : (Z.regLoc a.low).toFun w.1=e.low := by rw [h.1]; exact hx
    have wy : (Z.regLoc a.high).toFun w.2=e.high := by rw [h.2]; exact hy
    have aa : Z.pairAvailable H a.low a.high w.1 w.2 := by
      unfold pairAvailable
      rw [wx,wy]
      exact ⟨e,em,.inl ⟨rfl,rfl⟩⟩
    refine List.mem_map.mpr ⟨w,(Z.mem_actual_cells (H:=H)).mpr aa,?_⟩
    apply Subtype.ext
    rw [Z.physicalCross_key,wx,wy]
    exact Leaf.name_ofDistinct _ ▸ congrArg Subtype.val (Edge.canonical_low_high e)
  · let w := (y,x)
    have wx : (Z.regLoc a.low).toFun w.1=e.high := by rw [h.2]; exact hy
    have wy : (Z.regLoc a.high).toFun w.2=e.low := by rw [h.1]; exact hx
    have aa : Z.pairAvailable H a.low a.high w.1 w.2 := by
      unfold pairAvailable
      rw [wx,wy]
      exact ⟨e,em,.inr ⟨rfl,rfl⟩⟩
    refine List.mem_map.mpr ⟨w,(Z.mem_actual_cells (H:=H)).mpr aa,?_⟩
    apply Subtype.ext
    rw [Z.physicalCross_key,wx,wy]
    exact Leaf.name_ofDistinct _ ▸ congrArg Subtype.val (Edge.canonical_high_low e)

theorem actual_noncycle_mass (H : Graph (m+1+p))
    (available : ∀ e∈H.edges,Z.noncycleRegular e.low e.high) :
    H.edges.length+mass (withoutCycle Z.l).edges
      (fun e => missingMass (Z.pairAvailable H e.low e.high))=
      (withoutCycle Z.l).edges.length*(width n R*width n R) := by
  have check := (Z.cross_complete H available).length_eq
  rw [←check]
  unfold realizedCross
  rw [List.length_flatMap]
  simp only [List.length_map,Z.cells_length]
  change mass _ _+mass _ _=_
  rw [←mass_add]
  have sum : (fun e : Edge Z.l => mass (List.finRange _)
      (fun y => (palette (Z.pairAvailable H e.low e.high) y).length)+
      missingMass (Z.pairAvailable H e.low e.high))=(fun _ => width n R*width n R) :=
    funext (fun e => pair_stock (Z.pairAvailable H e.low e.high))
  rw [sum,mass_const,Nat.mul_comm]

end BHPT.SmallCore.Regular.Layout
