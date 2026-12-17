module
public import BHPT.AtomAnchorQueryScore

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def NativeAnchorPaint.queryPorts (P : NativeAnchorPaint v g c) (i : Fin g)
    (D : List (Fin v)) (y : Fin v) : List (NativePort v g×Fin c) :=
  (guestSlotPort i y,P.slotColor)::D.map (fun x => (anchorDirectPort i x y,P.directColor))

theorem NativeAnchorPaint.query_ports_exact (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box (P.queryCoeff b i D y) M) (y : Fin v) :
    (P.queryForecast z W b i D M M0 room).tagsAt [y]=P.queryPorts i D y := by
  simp only [AtomTupleForecast.tagsAt,NativeAnchorPaint.queryForecast,NativeAnchorPaint.queryTags,
    List.map_cons,List.map_map,Function.comp_def,anchorSlotQuery,anchorDirectQuery,
    anchorCoord,List.head?_cons,Option.getD_some,NativeAnchorPaint.queryPorts]

theorem physical_adjacent_right_inj (i : Fin g) {x z y : Fin v} (xy : x≠y) (zy : z≠y)
    (e : (physicalPort (g := g) (Edge.ofDistinct x y xy))=physicalPort (Edge.ofDistinct z y zy)) : x=z := by
  let a : PinName v g := ⟨x,y,i,xy⟩
  let b : PinName v g := ⟨z,y,i,zy⟩
  have edgeEq : a.edge=b.edge := by
    have h := congrArg literalPort e
    rw [physical_port_literal,physical_port_literal] at h
    exact Sum.inl.inj h
  rcases physical_name_exact edgeEq with h|h
  · exact h.1
  · exact False.elim (xy h.1)

theorem NativeAnchorPaint.query_ports_distinct (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (i : Fin g) (D : List (Fin v)) (y : Fin v) (nd : D.Nodup) (legal : P.queryLegal W i D y=true) :
    ((P.queryPorts i D y).map Prod.fst).Nodup := by
  have live := (NativeAnchorPaint.query_legal_parts legal).2.2
  simp only [NativeAnchorPaint.queryPorts,List.map_cons,List.map_map,Function.comp_def]
  refine List.nodup_cons.mpr ⟨?_,List.pairwise_map.mpr (nd.imp_of_mem ?_)⟩
  · intro used
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp used
    have ne := (live x hx).choose
    change anchorDirectPort i x y=guestSlotPort i y at eq
    simp only [anchorDirectPort,dite_eq_left ne,physicalPort,guestSlotPort,reduceCtorEq] at eq
  · intro x q hx hq nq eq
    have nx := (live x hx).choose
    have nq' := (live q hq).choose
    change anchorDirectPort i x y=anchorDirectPort i q y at eq
    rw [anchorDirectPort,dite_eq_left nx,anchorDirectPort,dite_eq_left nq'] at eq
    exact nq (physical_adjacent_right_inj i nx nq' eq)

def anchorQueryNames (i : Fin g) (D : List (Fin v)) (y : Fin v) : List (Name v g) :=
  .inr i :: .inl y :: D.map Sum.inl

theorem NativeAnchorPaint.query_ports_endpoints (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (i : Fin g) (D : List (Fin v)) (y : Fin v) (legal : P.queryLegal W i D y=true)
    (p : NativePort v g×Fin c) (mem : p∈P.queryPorts i D y) :
    (atomPair (literalPort p.1)).1∈anchorQueryNames i D y ∧
    (atomPair (literalPort p.1)).2∈anchorQueryNames i D y := by
  rcases List.mem_cons.mp mem with (rfl|m)
  · simp [guest_slot_literal,atomPair,anchorQueryNames]
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    have u := anchor_direct_port_endpoint i x y ((NativeAnchorPaint.query_legal_parts legal).2.2 x hx).choose
    have mx : (Sum.inl x : Name v g)∈anchorQueryNames i D y :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have my : (Sum.inl y : Name v g)∈anchorQueryNames i D y :=
      List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact u.elim (fun h => ⟨h.1 ▸ my,h.2 ▸ mx⟩) (fun h => ⟨h.1 ▸ mx,h.2 ▸ my⟩)

/-- Separate old predecessor coordinates make the actual native
row eligible for the same protection/merge/color experiment,
without treating the physical and guest-slot address as independent
when two fixed labels are close. -/
theorem NativeAnchorPaint.query_ports_far (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (i : Fin g) (D : List (Fin v)) (y : Fin v) (nd : D.Nodup) (legal : P.queryLegal W i D y=true)
    (Q : Name v g→Name v g→Prop) (r : Nat)
    (sep : ∀ a∈anchorQueryNames i D y,∀ b∈anchorQueryNames i D y,a≠b→¬Within Q r a b) :
    (P.queryPorts i D y).Pairwise (fun x z => ¬PairWithin Q r (atomPair (literalPort x.1)) (atomPair (literalPort z.1))) := by
  have p := List.pairwise_map.mp (P.query_ports_distinct W i D y nd legal)
  apply p.imp_of_mem
  intro x z hx hz xz
  obtain ⟨a,b⟩ := P.query_ports_endpoints W i D y legal x hx
  obtain ⟨m,n⟩ := P.query_ports_endpoints W i D y legal z hz
  exact actual_atom_tag_separation Q r (anchorQueryNames i D y) sep _ _
    (fun e => xz (literal_port_inj e)) a b m n

end BHPT.AtomPrep.PinMerge
