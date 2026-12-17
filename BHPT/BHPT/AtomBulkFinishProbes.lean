module
public import BHPT.AtomBulkFinishPattern

@[expose] public section

/-! # Reindexing the literal address reads of a prescribed cylinder

We attach to each read its *two actual names*. A name is either a
constant (guest, fixed anchor or prescribed host), or an index in the
shorter still-unassigned tuple. A read with no such index is frozen;
all other reads are native variable tags, even when their original
tag index has just been pinned. The witness below is a legal word,
not a color outcome and not an embedding into the realized ledger.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern
variable {v g c : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}

structure BulkSlice (J : BulkMenu S P) where
  shape : BulkPattern v
  full : shape.length=S.free
  witness : Trace v
  size : witness.length=holes shape
  legal : J.legal (plug shape witness)=true

abbrev Tip (v g : Nat) := Name v g ⊕ Nat

def localTip : Fin v ⊕ Nat→Tip v g
  | .inl y => .inl (.inl y)
  | .inr i => .inr i

def readTip (X : Trace v) : Tip v g → Option (Name v g)
  | .inl y => some y
  | .inr i => X[i]?.map Sum.inl

def nodeTip (S : AtomTemplate v g) (H : BulkPattern v) : Fin (S.free+S.fixed)→Tip v g :=
  Fin.addCases (fun x => localTip (locate H x.val)) (fun i => .inl (.inl (S.anchor i)))

structure ActiveProbe (v g c : Nat) where
  u : Tip v g
  w : Tip v g
  addr : Trace v → NativePort v g
  color : Fin c

namespace ActiveProbe

def moving (p : ActiveProbe v g c) : Option Nat :=
  match p.u,p.w with
  | .inr i,_ => some i
  | _,.inr i => some i
  | .inl _,.inl _ => none

def genuine (p : ActiveProbe v g c) (X : Trace v) : Prop :=
  ∃ a b, readTip X p.u=some a ∧ readTip X p.w=some b ∧
    (atomPair (literalPort (p.addr X))=(a,b) ∨
     atomPair (literalPort (p.addr X))=(b,a))

theorem frozen {p : ActiveProbe v g c} (h : p.moving=none) :
    ∃ a b,p.u=.inl a ∧ p.w=.inl b := by
  unfold moving at h
  split at h <;> grind

theorem used {p : ActiveProbe v g c} {i : Nat} (h : p.moving=some i) :
    p.u=.inr i ∨ p.w=.inr i := by
  unfold moving at h
  split at h <;> grind

private theorem asPair {p : ActiveProbe v g c} {X : Trace v}
    {a b : Name v g} (u : p.u=.inl a) (w : p.w=.inl b) (valid : p.genuine X) :
    atomPair (literalPort (p.addr X))=(a,b) ∨ atomPair (literalPort (p.addr X))=(b,a) := by
  obtain ⟨a',b',s,t,e⟩ := valid
  rw [u,readTip] at s
  rw [w,readTip] at t
  exact (Option.some.inj s).symm ▸ (Option.some.inj t).symm ▸ e

theorem fixed_eq {p : ActiveProbe v g c} {X Y : Trace v}
    (h : p.moving=none) (ok : p.genuine X) (ok' : p.genuine Y) : p.addr X=p.addr Y := by
  obtain ⟨a,b,u,w⟩ := frozen h
  have x := asPair u w ok
  have y := asPair u w ok'
  apply literal_port_inj
  apply atom_pair_reflect
  rcases x with x|x <;> rcases y with y|y <;> rw [x,y] <;> first | exact .inl rfl | exact .inr rfl

theorem tip_label {p : ActiveProbe v g c} {X : Trace v} {i : Nat}
    (h : p.moving=some i) (ok : p.genuine X) :
    ∃ y : Fin v,X[i]?=some y ∧
      ((Sum.inl y : Name v g)=(atomPair (literalPort (p.addr X))).1 ∨
       (Sum.inl y : Name v g)=(atomPair (literalPort (p.addr X))).2) := by
  obtain ⟨a,b,u,w,e⟩ := ok
  rcases used h with z|z
  · rw [z,readTip] at u
    cases q : X[i]? with
    | none => simp [q] at u
    | some y =>
      simp only [q,Option.map_some,Option.some.injEq] at u
      refine ⟨y,rfl,?_⟩
      rcases e with e|e <;> rw [e] <;> first | exact .inl u | exact .inr u
  · rw [z,readTip] at w
    cases q : X[i]? with
    | none => simp [q] at w
    | some y =>
      simp only [q,Option.map_some,Option.some.injEq] at w
      refine ⟨y,rfl,?_⟩
      rcases e with e|e <;> rw [e] <;> first | exact .inl w | exact .inr w

end ActiveProbe

namespace BulkSlice

variable {J : BulkMenu S P} (C : BulkSlice J)

def names : List (Name v g) :=
  .inr S.guest :: (pins C.shape ++ (List.finRange S.fixed).map S.anchor).map Sum.inl

theorem name_count (few : (pins C.shape).length≤3) (boundary : S.fixed≤2) :
    C.names.length≤6 := by
  simp only [names,List.length_cons,List.length_map,List.length_append,List.length_finRange]
  omega

def tipOK : Tip v g → Prop
  | .inl a => a∈C.names
  | .inr i => i<holes C.shape

theorem free_ok (a : Fin S.free) :
    C.tipOK (localTip (locate C.shape a.val)) := by
  have h := locate_mem C.shape a.val (by rw [C.full]; exact a.isLt)
  cases q : locate C.shape a.val with
  | inl y =>
    rw [q] at h
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,List.mem_append_left _ h,rfl⟩)
  | inr i => rw [q] at h; exact h

theorem node_ok (a : Fin (S.free+S.fixed)) : C.tipOK (nodeTip S C.shape a) := by
  refine Fin.addCases ?_ ?_ a
  · intro x
    rw [nodeTip,Fin.addCases_left]
    exact C.free_ok x
  · intro x
    rw [nodeTip,Fin.addCases_right]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨S.anchor x,List.mem_append_right _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩),rfl⟩)

noncomputable def slot (x : Fin S.free) : ActiveProbe v g c where
  u := .inl (.inr S.guest)
  w := localTip (locate C.shape x.val)
  addr X := (actualSlotTag (beforeActivation S) J.order x).port (plug C.shape X)
  color := J.slot x

noncomputable def physical (e : {e : Edge (S.free+S.fixed) // e∈S.graph.edges}) :
    ActiveProbe v g c where
  u := nodeTip S C.shape e.val.low
  w := nodeTip S C.shape e.val.high
  addr X := (actualEdgeTag (beforeActivation S) J.order e J.incident).port (plug C.shape X)
  color := J.edge e.val

noncomputable def probes : List (ActiveProbe v g c) :=
  (List.finRange S.free).map C.slot ++ S.graph.edges.attach.map C.physical

theorem trace_reads (X : Trace v) :
    J.reads (plug C.shape X)=C.probes.map (fun t => (t.addr X,t.color)) := by
  simp only [BulkMenu.reads,provisionalReads,nativeAtomTagPlan,List.map_append,List.map_map,
    probes,Function.comp_def]
  rfl

theorem probes_size : C.probes.length=S.free+S.graph.edges.length := by
  simp only [probes,List.length_append,List.length_map,List.length_finRange,List.length_attach]

theorem legal_word {X : Trace v} (ok : J.legal (plug C.shape X)=true) :
    ∃ R : AtomRealization (beforeActivation S),
      tupleRealization (beforeActivation S) (plug C.shape X)=some R := by
  simp only [BulkMenu.legal,provisionalLegal,Bool.and_eq_true] at ok
  exact Option.isSome_iff_exists.mp ok.1

theorem probes_distinct {X : Trace v} (len : X.length=holes C.shape)
    (ok : J.legal (plug C.shape X)=true) :
    (C.probes.map (fun t => t.addr X)).Nodup := by
  have length : (plug C.shape X).length=S.free :=
    (plug_length C.shape len).trans C.full
  obtain ⟨R,q⟩ := C.legal_word ok
  have n := native_atom_tags_distinct (beforeActivation S)
    J.order J.incident J.slot J.edge length q
  have keys : (J.reads (plug C.shape X)).map Prod.fst =
      (nativeAtomTagPlan (beforeActivation S) J.order J.incident J.slot J.edge).map
        (fun t => t.1.port (plug C.shape X)) := by
    rw [BulkMenu.reads,provisionalReads,List.map_map]
    rfl
  rw [←keys,C.trace_reads,List.map_map] at n
  exact n

theorem well_typed (t : ActiveProbe v g c) (mem : t∈C.probes) :
    C.tipOK t.u ∧ C.tipOK t.w := by
  rcases List.mem_append.mp mem with a|b
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    exact ⟨List.mem_cons_self ..,C.free_ok x⟩
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp b
    exact ⟨C.node_ok e.val.low,C.node_ok e.val.high⟩

private theorem actual_free {X : Trace v} (len : X.length=holes C.shape)
    {R : AtomRealization (beforeActivation S)}
    (q : tupleRealization (beforeActivation S) (plug C.shape X)=some R)
    (x : Fin S.free) :
    (plug C.shape X)[x.val]?=some (R.atFree x) ∧
      readTip (g := g) X (localTip (locate C.shape x.val))=some (Sum.inl (R.atFree x)) := by
  have h : (plug C.shape X).length=S.free := (plug_length C.shape len).trans C.full
  have atx : (plug C.shape X)[x.val]?=some (R.atFree x) := by
    rw [List.getElem?_eq_getElem (by rw [h]; exact x.isLt)]
    exact congrArg some ((congrFun (tuple_realization_embedding (S := beforeActivation S) h q)
      (Fin.castAdd S.fixed x)).trans (tuple_placement_on_slot (beforeActivation S) _ h x)).symm
  refine ⟨atx,?_⟩
  rw [locate_label C.shape len x.val (by rw [C.full]; exact x.isLt)] at atx
  cases eq : locate C.shape x.val with
  | inl y => rw [eq] at atx; exact congrArg (Option.map Sum.inl) atx
  | inr k => rw [eq] at atx; exact congrArg (Option.map Sum.inl) atx

private theorem actual_node {X : Trace v} (len : X.length=holes C.shape)
    {R : AtomRealization (beforeActivation S)}
    (q : tupleRealization (beforeActivation S) (plug C.shape X)=some R)
    (a : Fin (S.free+S.fixed)) :
    readTip X (nodeTip S C.shape a)=some (Sum.inl (R.embedding.toFun a)) := by
  refine Fin.addCases ?_ ?_ a
  · intro x
    rw [nodeTip,Fin.addCases_left]
    exact (C.actual_free len q x).2
  · intro x
    rw [nodeTip,Fin.addCases_right]
    exact congrArg (fun z : Fin v => some (Sum.inl z : Name v g)) (R.attends x).symm

theorem probes_law {X : Trace v} (len : X.length=holes C.shape)
    (ok : J.legal (plug C.shape X)=true) (t : ActiveProbe v g c) (mem : t∈C.probes) :
    t.genuine X := by
  obtain ⟨R,q⟩ := C.legal_word ok
  rcases List.mem_append.mp mem with a|b
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    have u := C.actual_free len q x
    refine ⟨.inr S.guest,.inl (R.atFree x),rfl,u.2,.inl ?_⟩
    simp only [slot,actualSlotTag,u.1,Option.getD_some,guest_slot_literal]
    rfl
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp b
    refine ⟨_,_,C.actual_node len q e.val.low,C.actual_node len q e.val.high,?_⟩
    simp only [physical,actualEdgeTag,q,physical_port_literal,atomPair]
    unfold Edge.map Edge.ofDistinct
    split
    · exact .inl rfl
    · exact .inr rfl

noncomputable def pinned : List (BulkColor v g c) :=
  (C.probes.filter (fun t => t.moving.isNone)).map (fun t => (t.addr C.witness,t.color))

noncomputable def rest : List (VariableTagSite v g × Fin c) :=
  C.probes.filterMap fun t => t.moving.map (fun i => (⟨i,t.addr⟩,t.color))

theorem rest_exists (q : VariableTagSite v g×Fin c) (m : q∈C.rest) :
    ∃ t∈C.probes,∃ i,t.moving=some i ∧ q=(⟨i,t.addr⟩,t.color) := by
  obtain ⟨t,mt,e⟩ := List.mem_filterMap.mp m
  cases h : t.moving with
  | none => simp [h] at e
  | some i =>
    simp only [h,Option.map_some,Option.some.injEq] at e
    exact ⟨t,mt,i,h,e.symm⟩

theorem moving_site (q : VariableTagSite v g×Fin c) (m : q∈C.rest) :
    q.1.coord<holes C.shape := by
  obtain ⟨t,mt,i,h,rfl⟩ := C.rest_exists q m
  obtain ⟨a,b⟩ := C.well_typed t mt
  rcases ActiveProbe.used h with z|z
  · rw [z] at a; exact a
  · rw [z] at b; exact b

theorem moving_label {X : Trace v} (len : X.length=holes C.shape)
    (ok : J.legal (plug C.shape X)=true) (q : VariableTagSite v g×Fin c) (m : q∈C.rest) :
    ∃ y : Fin v,X[q.1.coord]?=some y ∧
      ((Sum.inl y : Name v g)=(atomPair (literalPort (q.1.port X))).1 ∨
       (Sum.inl y : Name v g)=(atomPair (literalPort (q.1.port X))).2) := by
  obtain ⟨t,mt,i,h,rfl⟩ := C.rest_exists q m
  exact ActiveProbe.tip_label h (C.probes_law len ok t mt)

theorem pinned_card :
    C.pinned.length≤C.names.length*C.names.length := by
  let addresses := C.names.flatMap (fun a => C.names.map (Prod.mk a))
  let addr (t : ActiveProbe v g c) := t.addr C.witness
  let T := C.probes.filter (fun t => t.moving.isNone)
  have mapped : (T.map (fun t => atomPair (literalPort (addr t)))).Nodup := by
    have nd : (T.map addr).Nodup := (C.probes_distinct C.size C.legal).sublist
      (List.filter_sublist.map addr)
    exact List.pairwise_map.mpr ((List.pairwise_map.mp nd).imp
      (fun ne eq => ne (literal_port_inj (atom_pair_reflect (.inl eq)))))
  have subset : T.map (fun t => atomPair (literalPort (addr t))) ⊆ addresses := by
    intro p hp
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ct,f⟩ := List.mem_filter.mp mt
    obtain ⟨a,b,u,w⟩ := ActiveProbe.frozen (Option.isNone_iff_eq_none.mp f)
    obtain ⟨ha,hb⟩ := C.well_typed _ ct
    rw [u] at ha
    rw [w] at hb
    have e := ActiveProbe.asPair u w (C.probes_law C.size C.legal _ ct)
    change atomPair (literalPort (t.addr C.witness))∈addresses
    rcases e with e|e
    · rw [e]
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
    · rw [e]
      exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  have h := mapped.length_le_of_subset subset
  rw [List.length_map] at h
  rw [pinned,List.length_map]
  apply Nat.le_trans h
  apply flatMap_length_bound
  intro a _
  rw [List.length_map]
  exact Nat.le_refl _

theorem pinned_at_most_36 (few : (pins C.shape).length≤3) (boundary : S.fixed≤2) :
    C.pinned.length≤36 := Nat.le_trans C.pinned_card
  (Nat.mul_le_mul (C.name_count few boundary) (C.name_count few boundary))

noncomputable def floating (X : Trace v) :=
  C.rest.map (fun q => (q.1.port X,q.2))

theorem floating_sublist (X : Trace v) :
    List.Sublist (C.floating X) (J.reads (plug C.shape X)) := by
  rw [trace_reads]
  let k (t : ActiveProbe v g c) : Option (VariableTagSite v g × Fin c) :=
    t.moving.map (fun i => (⟨i,t.addr⟩,t.color))
  suffices ∀ L : List (ActiveProbe v g c),
      List.Sublist ((L.filterMap k).map (fun q => (q.1.port X,q.2)))
        (L.map (fun t => (t.addr X,t.color))) from this C.probes
  intro L
  induction L with
  | nil => exact List.Sublist.refl _
  | cons t L ih =>
    rw [List.filterMap_cons,List.map_cons]
    cases h : t.moving with
    | none =>
      have a : k t=none := by simp [k,h]
      rw [a]
      exact List.Sublist.cons _ ih
    | some i =>
      have a : k t=some (⟨i,t.addr⟩,t.color) := by simp [k,h]
      rw [a]
      exact List.Sublist.cons_cons _ ih

theorem pinned_sublist :
    List.Sublist C.pinned (J.reads (plug C.shape C.witness)) := by
  rw [trace_reads]
  exact List.filter_sublist.map _

theorem product_split {X : Trace v} (len : X.length=holes C.shape)
    (ok : J.legal (plug C.shape X)=true) (f : BulkColor v g c→Rat) :
    ((J.reads (plug C.shape X)).map f).prod=
      (C.pinned.map f).prod*((C.floating X).map f).prod := by
  rw [trace_reads]
  let k (t : ActiveProbe v g c) : Option (VariableTagSite v g × Fin c) :=
    t.moving.map (fun i => (⟨i,t.addr⟩,t.color))
  let fixed := fun t : ActiveProbe v g c => t.moving.isNone
  suffices ∀ L : List (ActiveProbe v g c), L⊆C.probes →
      ((L.map (fun t => (t.addr X,t.color))).map f).prod =
        (((L.filter fixed).map (fun t => (t.addr C.witness,t.color))).map f).prod *
        (((L.filterMap k).map (fun q => (q.1.port X,q.2))).map f).prod from
    this C.probes (List.Subset.refl _)
  intro L
  induction L with
  | nil => intro _; simp
  | cons t L ih =>
    intro sub
    have m := sub (List.mem_cons_self ..)
    have prev := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [List.filter_cons,List.filterMap_cons,List.map_cons,List.map_cons,List.prod_cons,prev]
    cases h : t.moving with
    | none =>
      have e := ActiveProbe.fixed_eq h (C.probes_law len ok t m) (C.probes_law C.size C.legal t m)
      have a : k t=none := by simp [k,h]
      have b : fixed t=true := by simp [fixed,h]
      rw [a,ite_eq_left b]
      simp only [List.map_cons,List.prod_cons,e,Rat.mul_assoc]
    | some i =>
      have a : k t=some (⟨i,t.addr⟩,t.color) := by simp [k,h]
      have b : fixed t=false := by simp [fixed,h]
      rw [a,b]
      simp only [Bool.false_eq_true,ite_false,List.map_cons,List.prod_cons]
      rw [←Rat.mul_assoc,Rat.mul_comm (f (t.addr X,t.color)),Rat.mul_assoc]

end BulkSlice
end BHPT.AtomPrep.PinMerge
