module
public import BHPT.AtomAnchorNative

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

private theorem singleton_tuple {T : List (Fin v)} (h : T∈labelTuples v 1) :
    ∃ y,T=[y] := by
  have len := label_tuple_length h
  cases T with
  | nil => simp at len
  | cons y L =>
    have e : L=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at len; omega)
    exact ⟨y,by rw [e]⟩

theorem label_tuples_one (v : Nat) : labelTuples v 1=(List.finRange v).map (fun y => [y]) := by
  simp only [labelTuples]
  induction List.finRange v with
  | nil => rfl
  | cons y L ih =>
    simp only [List.flatMap_cons,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    exact congrArg (List.cons [y]) ih

def anchorCoord (z : Fin v) (T : List (Fin v)) : Fin v :=
  (T.head?).getD z

def anchorSlotQuery (z : Fin v) (i : Fin g) : VariableTagSite v g :=
  ⟨0,fun T => guestSlotPort i (anchorCoord z T)⟩

def anchorDirectPort (i : Fin g) (x y : Fin v) : NativePort v g :=
  if z : x≠y then physicalPort (Edge.ofDistinct x y z) else guestSlotPort i y

def anchorDirectQuery (z : Fin v) (i : Fin g) (x : Fin v) : VariableTagSite v g :=
  ⟨0,fun T => anchorDirectPort i x (anchorCoord z T)⟩

def NativeAnchorPaint.queryTags (P : NativeAnchorPaint v g c) (z : Fin v) (i : Fin g) (D : List (Fin v)) :
    List (VariableTagSite v g×Fin c) :=
  (anchorSlotQuery z i,P.slotColor)::(D.map fun x => (anchorDirectQuery z i x,P.directColor))

def NativeAnchorPaint.queryEdge (P : NativeAnchorPaint v g c) (x y : Fin v) : Bool :=
  if e : x≠y then P.staticEdge (Edge.ofDistinct x y e) else false

def NativeAnchorPaint.queryLegal (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (i : Fin g) (D : List (Fin v)) (y : Fin v) : Bool :=
  W y && P.staticSlot i y && D.all (fun x => P.queryEdge x y)

def NativeAnchorPaint.queryScale (P : NativeAnchorPaint v g c) (x y : Fin v) : Rat :=
  if e : x≠y then P.directScale (Edge.ofDistinct x y e) else 0

def NativeAnchorPaint.queryCoeff (P : NativeAnchorPaint v g c) (b : Fin v→Rat)
    (i : Fin g) (D : List (Fin v)) (y : Fin v) : Rat :=
  (P.base y*P.slotScale i y*(D.map (fun x => P.queryScale x y)).prod*b y)/(v:Rat)

theorem NativeAnchorPaint.query_legal_parts {P : NativeAnchorPaint v g c} {W : Fin v→Bool}
    {i : Fin g} {D : List (Fin v)} {y : Fin v} (h : P.queryLegal W i D y=true) :
    W y=true ∧ P.staticSlot i y=true ∧
      ∀ x∈D,∃ e : x≠y,P.staticEdge (Edge.ofDistinct x y e)=true := by
  have p := Bool.and_eq_true_iff.mp h
  have f := Bool.and_eq_true_iff.mp p.1
  refine ⟨f.1,f.2,?_⟩
  intro x hx
  have yy := List.all_eq_true.mp p.2 x hx
  by_cases ne : x≠y
  · refine ⟨ne,?_⟩
    simpa only [NativeAnchorPaint.queryEdge,dite_eq_left ne] using yy
  · simp only [NativeAnchorPaint.queryEdge,dite_eq_right ne] at yy
    cases yy

theorem anchor_direct_port_endpoint (i : Fin g) (x y : Fin v) (ne : x≠y) :
    ((Sum.inl y : Name v g)=(atomPair (literalPort (anchorDirectPort i x y))).1 ∧
      (Sum.inl x : Name v g)=(atomPair (literalPort (anchorDirectPort i x y))).2) ∨
    ((Sum.inl x : Name v g)=(atomPair (literalPort (anchorDirectPort i x y))).1 ∧
      (Sum.inl y : Name v g)=(atomPair (literalPort (anchorDirectPort i x y))).2) := by
  rw [anchorDirectPort,dite_eq_left ne,physical_port_literal]
  simp only [atomPair]
  unfold Edge.ofDistinct
  split
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

/-- One-fixed-guest, at most two predecessor atoms are primitive
one-free-coordinate rows of the already checked joint tag sampler.
Legality discards loops before a physical port is evaluated. -/
def NativeAnchorPaint.queryForecast (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box (P.queryCoeff b i D y) M) :
    AtomTupleForecast v g c where
  free := 1
  freePos := Nat.zero_lt_succ _
  tags := P.queryTags z i D
  legal T := P.queryLegal W i D (anchorCoord z T)
  weight T := P.queryCoeff b i D (anchorCoord z T)
  range := M
  range0 := M0
  weightBound T := room (anchorCoord z T)
  tagIndex := by
    intro t m
    rcases List.mem_cons.mp m with (rfl|p)
    · exact Nat.zero_lt_succ _
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
      exact Nat.zero_lt_succ _
  tagLabel := by
    intro T m legal t mem
    obtain ⟨y,rfl⟩ := singleton_tuple m
    rcases List.mem_cons.mp mem with (rfl|p)
    · refine ⟨y,rfl,.inr ?_⟩
      simp only [anchorSlotQuery,anchorCoord,List.head?_cons,Option.getD_some,guest_slot_literal,atomPair]
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp p
      have A := (NativeAnchorPaint.query_legal_parts legal).2.2 x hx
      obtain ⟨ne,_⟩ := A
      have atp := anchor_direct_port_endpoint i x y ne
      exact ⟨y,rfl,atp.elim (fun h => .inl h.1) (fun h => .inr h.2)⟩

theorem NativeAnchorPaint.query_size (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box (P.queryCoeff b i D y) M) :
    (P.queryForecast z W b i D M M0 room).tags.length=D.length+1 := by
  simp only [NativeAnchorPaint.queryForecast,NativeAnchorPaint.queryTags,List.length_cons,List.length_map]

end BHPT.AtomPrep.PinMerge
