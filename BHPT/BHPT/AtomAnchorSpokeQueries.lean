module
public import BHPT.AtomAnchorActualWatch
public import BHPT.AtomAnchorNormalRows

@[expose] public section

/-! One-variable native address geometry. Addresses with a common
variable u already separate if their distinct fixed endpoints are
far at twice the read radius. This avoids spending a separate
unnecessary near-u exclusion in the row normalizer. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

theorem pair_spokes_far {α : Type} (Q : α→α→Prop) (r : Nat) {x y u : α}
    (far : ¬Within Q (2*r) x y) :
    ¬PairWithin Q r (x,u) (y,u) := by
  intro h
  rcases h with h|h
  · exact far (radius_widen (by omega) h.1)
  · exact far (by simpa only [Nat.two_mul] using radius_join h.1 h.2)

theorem swap_pair_left {α : Type} {Q : α→α→Prop} {r : Nat} {x y : α} {b : α×α} :
    PairWithin Q r (x,y) b.swap↔PairWithin Q r (x,y) b := by
  rcases b with ⟨a,b⟩
  exact ⟨fun h => h.elim Or.inr Or.inl,fun h => h.elim Or.inr Or.inl⟩

theorem swap_pair_right {α : Type} {Q : α→α→Prop} {r : Nat} {x y : α} {b : α×α} :
    PairWithin Q r (y,x) b↔PairWithin Q r (x,y) b := by
  exact ⟨fun h => h.elim (fun t => .inr ⟨t.2,t.1⟩) (fun t => .inl ⟨t.2,t.1⟩),
     fun h => h.elim (fun t => .inr ⟨t.2,t.1⟩) (fun t => .inl ⟨t.2,t.1⟩)⟩

def fixedQueryNames (i : Fin g) (D : List (Fin v)) : List (Name v g) :=
  .inr i :: D.map Sum.inl

def FixedQueryGood (Q : Name v g→Name v g→Prop) (r : Nat) (i : Fin g) (D : List (Fin v)) : Prop :=
  D.Nodup ∧ ∀ x∈fixedQueryNames i D,∀ y∈fixedQueryNames i D,x≠y→¬Within Q (2*r) x y

noncomputable def fixedQueryWindow (Q : Name v g→Name v g→Prop) (r : Nat)
    (i : Fin g) (D : List (Fin v)) (_u : Fin v) : Bool := by
  classical
  exact if FixedQueryGood Q r i D then true else false

theorem good_fixed_window {Q : Name v g→Name v g→Prop} {r : Nat} {i : Fin g} {D : List (Fin v)}
    (h : FixedQueryGood Q r i D) (u : Fin v) : fixedQueryWindow Q r i D u=true := by
  simp [fixedQueryWindow,h]

theorem fixed_window_good {Q : Name v g→Name v g→Prop} {r : Nat} {i : Fin g} {D : List (Fin v)}
    {u : Fin v} (h : fixedQueryWindow Q r i D u=true) : FixedQueryGood Q r i D := by
  by_cases e : FixedQueryGood Q r i D
  · exact e
  · simp [fixedQueryWindow,e] at h

theorem zero_window_loss {Q : Name v g→Name v g→Prop} {r : Nat} {i : Fin g} {D : List (Fin v)}
    (h : FixedQueryGood Q r i D) : anchorReject (fixedQueryWindow Q r i D)=0 := by
  have e : fixedQueryWindow Q r i D=fun _ => true := funext (good_fixed_window h)
  simp [anchorReject,e]

def coloredQueryPorts (P : NativeAnchorPaint v g c) (i : Fin g)
    (D : List (Fin v×Fin c)) (u : Fin v) : List (NativePort v g×Fin c) :=
  (guestSlotPort i u,P.slotColor)::D.map (fun p => (anchorDirectPort i p.1 u,p.2))

theorem edge_spoke {i : Fin g} {u x : Fin v} (ne : x≠u) :
    atomPair (literalPort (anchorDirectPort i x u))=(.inl x,.inl u) ∨
    atomPair (literalPort (anchorDirectPort i x u))=(.inl u,.inl x) := by
  rcases anchor_direct_port_endpoint i x u ne with e|e
  · exact .inr (Prod.ext e.1.symm e.2.symm)
  · exact .inl (Prod.ext e.1.symm e.2.symm)

theorem colored_ports_far (P : NativeAnchorPaint v g c) (Q : Name v g→Name v g→Prop) (r : Nat)
    (i : Fin g) (D : List (Fin v×Fin c)) (u : Fin v) (W : Fin v→Bool)
    (fixed : FixedQueryGood Q r i (D.map Prod.fst))
    (legal : P.queryLegal W i (D.map Prod.fst) u=true) :
    (coloredQueryPorts P i D u).Pairwise (fun t k =>
      ¬PairWithin Q r (atomPair (literalPort t.1)) (atomPair (literalPort k.1))) := by
  have live := (NativeAnchorPaint.query_legal_parts legal).2.2
  have guest : (.inr i : Name v g)∈fixedQueryNames i (D.map Prod.fst) := List.mem_cons_self
  have host (t : Fin v×Fin c) (m : t∈D) :
      (.inl t.1 : Name v g)∈fixedQueryNames i (D.map Prod.fst) := by
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨t.1,List.mem_map.mpr ⟨t,m,rfl⟩,rfl⟩
  have edge (t : Fin v×Fin c) (m : t∈D) :=
    edge_spoke (i:=i) ((live t.1 (List.mem_map.mpr ⟨t,m,rfl⟩)).choose)
  have spine := List.pairwise_map.mp fixed.1
  unfold coloredQueryPorts
  apply List.pairwise_cons.mpr
  constructor
  · intro t mt h
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mt
    have ge : atomPair (literalPort (guestSlotPort i u))=(.inr i,.inl u) := by
      rw [guest_slot_literal]
      rfl
    change PairWithin Q r (atomPair (literalPort (guestSlotPort i u)))
      (atomPair (literalPort (anchorDirectPort i j.1 u))) at h
    rw [ge] at h
    have far := pair_spokes_far Q r (u:=(.inl u : Name v g)) (fixed.2 _ guest _ (host j m) (by simp))
    rcases edge j m with t|t
    · rw [t] at h; exact far h
    · rw [t] at h; exact far (swap_pair_left.mp h)
  · apply List.pairwise_map.mpr
    apply spine.imp_of_mem
    intro t k ht hk sep h
    change PairWithin Q r (atomPair (literalPort (anchorDirectPort i t.1 u)))
      (atomPair (literalPort (anchorDirectPort i k.1 u))) at h
    have far := pair_spokes_far Q r (u:=(.inl u : Name v g))
      (fixed.2 _ (host t ht) _ (host k hk) (fun e => sep (Sum.inl.inj e)))
    rcases edge t ht with (a|a) <;> rcases edge k hk with (b|b) <;> rw [a,b] at h
    · exact far h
    · exact far (swap_pair_left.mp h)
    · exact far (swap_pair_right.mp h)
    · exact far (swap_pair_left.mp (swap_pair_right.mp h))

private theorem singleton_word {T : List (Fin v)} (m : T∈labelTuples v 1) : ∃ y,T=[y] := by
  rw [label_tuples_one] at m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  exact ⟨y,rfl⟩

theorem NativeAnchorPaint.public_menu_separated (P : NativeAnchorPaint v g c)
    (Q : Name v g→Name v g→Prop) (r : Nat) (z : Fin v)
    (b : Fin g→List (Fin v)→Fin v→Rat) (M : Rat) (M0 : 0≤M)
    (room : ∀ i D y,Box (P.queryCoeff (b i D) i D y) M)
    {J : AtomTupleForecast v g c} (member : J∈P.queryMenu z (fixedQueryWindow Q r) b M M0 room)
    (T : List (Fin v)) (mt : T∈labelTuples v J.free) (live : J.legal T=true) :
    (J.tagsAt T).Pairwise (fun u w =>
      ¬PairWithin Q r (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) := by
  obtain ⟨i,_,part⟩ := List.mem_flatMap.mp member
  obtain ⟨D,_,rfl⟩ := List.mem_map.mp part
  change T∈labelTuples v 1 at mt
  obtain ⟨y,rfl⟩ := singleton_word mt
  change P.queryLegal (fixedQueryWindow Q r i D) i D y=true at live
  let L := D.map (fun x => (x,P.directColor))
  have d : L.map Prod.fst=D := by simp [L,List.map_map,Function.comp_def]
  have valid := fixed_window_good (NativeAnchorPaint.query_legal_parts live).1
  have result := colored_ports_far P Q r i L y (fixedQueryWindow Q r i D) (d.symm ▸ valid) (d.symm ▸ live)
  rw [P.query_ports_exact]
  simpa only [L,coloredQueryPorts,NativeAnchorPaint.queryPorts,List.map_map,Function.comp_def] using result

theorem NativeAnchorPaint.public_probe_separated (P : NativeAnchorPaint v g c)
    (Q : Name v g→Name v g→Prop) (r : Nat) (z y : Fin v) (i : Fin g) (D : List (Fin v)) (c' : Fin c)
    (b : Fin v→Rat) (M : Rat) (M0 : 0≤M)
    (room : ∀ x,Box (P.queryCoeff (fun u => b u*P.probeScale c' y u) i D x) M)
    (T : List (Fin v)) (mt : T∈labelTuples v 1)
    (live : (P.probeForecast z y c' (fixedQueryWindow Q r i (D++[y])) b i D M M0 room).legal T=true) :
    ((P.probeForecast z y c' (fixedQueryWindow Q r i (D++[y])) b i D M M0 room).tagsAt T).Pairwise
      (fun u w => ¬PairWithin Q r (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) := by
  obtain ⟨x,rfl⟩ := singleton_word mt
  change P.queryLegal (fixedQueryWindow Q r i (D++[y])) i (D++[y]) x=true at live
  let L := D.map (fun x => (x,P.directColor))++[(y,c')]
  have d : L.map Prod.fst=D++[y] := by simp [L,List.map_map,Function.comp_def]
  have valid := fixed_window_good (NativeAnchorPaint.query_legal_parts live).1
  have proof := colored_ports_far P Q r i L x (fixedQueryWindow Q r i (D++[y])) (d.symm ▸ valid) (d.symm ▸ live)
  simpa only [L,coloredQueryPorts,List.map_append,List.map_cons,List.map_nil,List.map_map,List.cons_append,
    NativeAnchorPaint.probeForecast,NativeAnchorPaint.queryTags,AtomTupleForecast.tagsAt,
    anchorSlotQuery,anchorDirectQuery,anchorCoord,List.head?_cons,Option.getD_some,Function.comp_def] using proof

end BHPT.AtomPrep.PinMerge
