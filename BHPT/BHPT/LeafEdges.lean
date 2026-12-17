module
public import BHPT.LeafVertices
public import BHPT.Orientation

@[expose] public section

namespace BHPT.Leaf

open Binary
variable {m w : Nat} {F : Family m}

abbrev Occurrence (F : Family m) := (i : Fin m) × Edge (F i).order

def occurrences (F : Family m) : List (Occurrence F) :=
  (List.finRange m).flatMap fun i => (F i).graph.edges.map fun e => ⟨i,e⟩

theorem occurs_iff {o : Occurrence F} : o ∈ occurrences F ↔ o.2∈(F o.1).graph.edges := by
  obtain ⟨i,e⟩ := o
  constructor
  · intro hm
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp hj
    have hi : j=i := congrArg Sigma.fst eq
    subst j
    cases eq
    exact hf
  · intro h
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨e,h,rfl⟩⟩

theorem occurrences_unique (F : Family m) : (occurrences F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (fun e => (⟨i,e⟩ : Occurrence F)) (fun _ _ ne eq => by cases eq; exact ne rfl)
      (F i).graph.nodup
  · exact (List.nodup_finRange m).imp (fun {i j} hn x hx y hy eq => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hy
      exact hn (congrArg Sigma.fst eq))

def internal (P : Frames F w) (o : Occurrence F) : Bool :=
  (P o.1).active o.2.low && (P o.1).active o.2.high

def oldName (P : Frames F w) (o : Occurrence F) : Orientation.Arc w :=
  Orientation.name ((P o.1).pin o.2.low,(P o.1).pin o.2.high)

def oldNames (P : Frames F w) : List (Orientation.Arc w) :=
  ((occurrences F).filter (internal P)).map (oldName P)

/-- Every unplaced vertex has only its retained parent as neighbor. -/
def LeafEdges (P : Frames F w) : Prop :=
  ∀ i x y, (P i).active x=false → (F i).graph.Adj x y → y=(P i).parent x

theorem name_ofDistinct {x y : Fin w} (ne : x≠y) :
    (Edge.ofDistinct x y ne).val = Orientation.name (x,y) := by
  by_cases h : x.val<y.val
  · simp [Edge.ofDistinct,Orientation.name,h,Nat.le_of_lt h]
  · have hn : ¬ x.val ≤ y.val := by
      have e : x.val≠y.val := fun h => ne (Fin.ext h)
      omega
    simp [Edge.ofDistinct,Orientation.name,h,hn]

theorem sorted_name_inj {a b c d : Fin w} (h : Orientation.name (a,b)=Orientation.name (c,d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold Orientation.name at h
  split at h <;> split at h
  · exact .inl (Prod.mk.inj h)
  · exact .inr (Prod.mk.inj h)
  · have e := Prod.mk.inj h
    exact .inr ⟨e.2,e.1⟩
  · have e := Prod.mk.inj h
    exact .inl ⟨e.2,e.1⟩

theorem map_edge_inj {v : Nat} (f : Edge.Embedding v w) {e e' : Edge v}
    (eq : Edge.map f e=Edge.map f e') : e=e' := by
  have h : Orientation.name (f.toFun e.low,f.toFun e.high) =
      Orientation.name (f.toFun e'.low,f.toFun e'.high) := by
    have p := congrArg Subtype.val eq
    unfold Edge.map at p
    rwa [name_ofDistinct,name_ofDistinct] at p
  rcases sorted_name_inj h with d|s
  · exact Subtype.ext (Prod.ext (f.injective d.1) (f.injective d.2))
  · have p := e.property
    have q := e'.property
    change e.low.val < e.high.val at p
    change e'.low.val < e'.high.val at q
    rw [f.injective s.1,f.injective s.2] at p
    omega

noncomputable def finalEdge (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) (o : Occurrence F) : Edge w :=
  Edge.map (embeddings P B ok o.1) o.2

theorem finalName (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) (o : Occurrence F) :
    (finalEdge P B ok o).val = Orientation.name (final P B o.1 o.2.low,final P B o.1 o.2.high) :=
  name_ofDistinct (fun eq => o.2.low_ne_high ((embeddings P B ok o.1).injective eq))

theorem internal_final (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) {o : Occurrence F} (hi : internal P o=true) :
    (finalEdge P B ok o).val = oldName P o := by
  have h : (P o.1).active o.2.low=true ∧ (P o.1).active o.2.high=true := Bool.and_eq_true_iff.mp hi
  rw [finalName,final_pin P B h.1,final_pin P B h.2,oldName]

theorem terminal_final (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) (leafEdges : LeafEdges P) {o : Occurrence F}
    (hm : o∈occurrences F) (h : internal P o=false) :
    ∃ t∈B.tickets, t.guest=o.1 ∧ (finalEdge P B ok o).val = Orientation.name t.edge := by
  let i := o.1
  let e := o.2
  have he := occurs_iff.mp hm
  have adj : (F i).graph.Adj e.low e.high := ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  cases hl : (P i).active e.low
  · have ep := leafEdges i e.low e.high hl adj
    have hp := (P i).parentActive e.low hl
    have eh : (P i).active e.high=true := ep ▸ hp
    let t := ticket P B hl
    refine ⟨t,ticket_mem P B hl,ticket_guest P B hl,?_⟩
    rw [finalName]
    change Orientation.name (final P B i e.low,final P B i e.high)=Orientation.name t.edge
    rw [final_tip P B hl,final_pin P B eh,ep,←ticket_tail P B hl]
    exact Orientation.name_swap t.edge
  · have hh : (P i).active e.high=false := by
      change ((P i).active e.low && (P i).active e.high)=false at h
      simpa [hl] using h
    have ep := leafEdges i e.high e.low hh ((F i).graph.adj_symm adj)
    have hp := (P i).parentActive e.high hh
    have el : (P i).active e.low=true := ep ▸ hp
    let t := ticket P B hh
    refine ⟨t,ticket_mem P B hh,ticket_guest P B hh,?_⟩
    rw [finalName]
    change Orientation.name (final P B i e.low, final P B i e.high)=Orientation.name t.edge
    rw [final_pin P B el,final_tip P B hh,ep,←ticket_tail P B hh]
    rfl

end BHPT.Leaf
