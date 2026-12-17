module
public import BHPT.AtomBulkFinishTicket

@[expose] public section

/-! # Checking the required color floors only at available ports

The two endpoints of a requested physical color are a free letter
and either a different free letter or an actual attachment. They
are separated on the geometric *word*, not by assuming every host
edge is available. A prior pin use of a dense resource is handled
by its zero realized color, not by a static exclusion count.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern

variable {v g c r : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
  {home : Fin g→Fin v→Prop} {Q : BulkGround home r} {ρ : Rat}

theorem placed_edge_allowed (Q : BulkGround home r)
    (T : AtomRealization (beforeActivation S)) (X : Trace v)
    (len : X.length=S.free) (realized : tupleRealization (beforeActivation S) X=some T)
    (ok : (Q.exclusions S).pass X=true) (t : LocalEdge S) (f : t.low.val<S.free) :
    T.embedding.toFun t.low∉Q.banned (.inl (T.embedding.toFun t.high)) := by
  obtain ⟨unary,apart⟩ := ((Q.exclusions S).spec X).mp ok
  have free (x : Fin (S.free+S.fixed)) (h : x.val<S.free) :
      T.embedding.toFun x∈X := by
    let a : Fin S.free := ⟨x.val,h⟩
    have p : x=Fin.castAdd S.fixed a := Fin.ext rfl
    rw [p,tuple_realization_embedding (S:=beforeActivation S) len realized]
    change tuplePlacement (beforeActivation S) X len (Fin.castAdd (beforeActivation S).fixed a)∈X
    exact (congrArg (fun y => y∈X) (tuple_placement_on_slot (beforeActivation S) X len a)).mpr
      (List.getElem_mem ..)
  have m := free _ f
  by_cases b : t.high.val<S.free
  · have u := free _ b
    have w := apart.imp (S:=fun x y => x≠y→x∉(Q.exclusions S).pair y)
      (fun h _ => h)
    have z := apart.imp (S:=fun y x => x≠y→x∉(Q.exclusions S).pair y)
      (fun h _ a => h (Q.flip _ _ a))
    exact w.forall_of_forall_of_flip (fun _ _ h => False.elim (h rfl)) z m u
      (fun d => t.low_ne_high (T.embedding.injective d))
  · have h : T.embedding.toFun t.high=S.anchor (fixedEnd S t b) :=
      fixed_end (S:=beforeActivation S) T t b
    rw [h]
    intro paid
    apply unary _ m
    exact List.mem_flatMap.mpr ⟨.inl (S.anchor (fixedEnd S t b)),
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,
        List.mem_map.mpr ⟨fixedEnd S t b,List.mem_finRange _,rfl⟩,rfl⟩),paid⟩

/-- Every far-pair request for these palette indices fits the
pre-exposure reserve. A lower bound is not needed at excluded ports. -/
structure BulkFloors (P : BulkPaint v g c) (Q : BulkGround home r)
    (S : AtomTemplate v g) (slot : Fin S.free→Fin c) (edge : LocalEdge S→Fin c)
    (ρ : Rat) : Prop where
  fresh : ∀ i y,y∉Q.banned (.inr S.guest)→
    ρ≤P.density (guestSlotPort S.guest y,slot i)
  pair : ∀ t∈S.graph.edges,∀ y z,y∉Q.banned (.inl z)→∀ ne : y≠z,
    ρ≤P.density (physicalPort (Edge.ofDistinct y z ne),edge t)

theorem BulkFloors.room {slots : Fin S.free→Fin c} {edges : LocalEdge S→Fin c}
    (L : BulkFloors P Q S slots edges ρ)
    (o : 0<v) (inc : S.freeIncident) (X : Trace v)
    (ok : provisionalLegal S (Q.exclusions S).pass X=true)
    (a : BulkColor v g c) (m : a∈provisionalReads S o inc slots edges X) :
    ρ≤P.density a := by
  obtain ⟨q,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨T,t⟩ := Option.isSome_iff_exists.mp q
  have len : X.length=S.free := by
    by_cases e : X.length=S.free
    · exact e
    · unfold tupleRealization at t
      change ¬X.length=(beforeActivation S).free at e
      rw [dite_eq_right e] at t
      cases t
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp ms with slot|edge
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp slot
    have hx : x.val<X.length := by rw [len];exact x.isLt
    have u := (((Q.exclusions S).spec X).mp h).1 (X[x.val]) (List.getElem_mem hx)
    have p : X[x.val]∉Q.banned (.inr S.guest) :=
      fun e => u (List.mem_flatMap.mpr ⟨_,List.mem_cons_self ..,e⟩)
    change ρ≤P.density (guestSlotPort S.guest (X[x.val]?.getD ⟨0,o⟩),slots x)
    rw [List.getElem?_eq_getElem hx]
    exact L.fresh _ _ p
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp edge
    have w := placed_edge_allowed Q T X len t h e.val (edge_free inc e.val e.property)
    have ne : T.embedding.toFun e.val.low≠T.embedding.toFun e.val.high :=
      fun eq => e.val.low_ne_high (T.embedding.injective eq)
    have addr : (actualEdgeTag (beforeActivation S) o e inc).port X=
        physicalPort (Edge.map T.embedding e.val) := by simp [actualEdgeTag,t]
    change ρ≤P.density ((actualEdgeTag (beforeActivation S) o e inc).port X,edges e.val)
    rw [addr]
    exact L.pair e.val e.property _ _ w ne

end BHPT.AtomPrep.PinMerge
