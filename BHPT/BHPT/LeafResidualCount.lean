module
public import BHPT.AtomEdgeRejoin

@[expose] public section

namespace BHPT.Leaf

open Binary
variable {m v : Nat} {F : Family m} {T : Tree}

def Frame.internalEdge (P : Frame T v) (e : Edge T.order) :=
  P.active e.low && P.active e.high

def Frame.pending (P : Frame T v) :=
  (List.finRange T.order).filter (fun x => !P.active x)

def Frame.owner (P : Frame T v) (e : Edge T.order) :=
  if P.active e.low then e.high else e.low

private theorem Frame.owner_false (P : Frame T v) (e : Edge T.order) (h : P.internalEdge e=false) :
    P.active (P.owner e)=false := by
  unfold Frame.internalEdge at h
  cases a : P.active e.low <;> simp [Frame.owner,a] at h ⊢
  exact h

private theorem Frame.owner_name (P : Frame T v)
    (parent : ∀ x y,P.active x=false→T.graph.Adj x y→y=P.parent x)
    {e : Edge T.order} (h : P.internalEdge e=false) (m : e∈T.graph.edges) :
    e.val=Orientation.name (P.owner e,P.parent (P.owner e)) := by
  have a : T.graph.Adj e.low e.high := ⟨e,m,.inl ⟨rfl,rfl⟩⟩
  have d : e.val=Orientation.name (e.low,e.high) := by
    unfold Orientation.name
    change e.val = if e.low.val≤e.high.val then (e.low,e.high) else (e.high,e.low)
    have h' : e.low.val≤e.high.val := Nat.le_of_lt e.property
    rw [ite_eq_left h']; rfl
  cases z : P.active e.low
  · have p := parent e.low e.high z a
    simpa only [Frame.owner,z,ite_false,Bool.false_eq_true,p] using d
  · have f := P.owner_false e h
    have he : P.owner e=e.high := by simp [Frame.owner,z]
    rw [he] at f ⊢
    have p := parent e.high e.low f (T.graph.adj_symm a)
    rw [←p]
    exact d.trans (Orientation.name_swap (e.low,e.high)).symm

private theorem Frame.pending_adj (P : Frame T v) (x : Fin T.order) (pend : P.active x=false) :
    ∃ y,T.graph.Adj x y := by
  let y := P.parent x
  have yactive := P.parentActive x pend
  have ne : x≠y := by
    intro e
    change P.active y=true at yactive
    rw [←e,pend] at yactive
    cases yactive
  obtain ⟨q⟩ := T.connected x y
  cases qt : q.tail with
  | nil =>
    have b := q.endpoint
    rw [qt] at b
    change some x=some y at b
    exact False.elim (ne (Option.some.inj b))
  | cons z Z =>
    have h := q.isWalk
    rw [qt] at h
    exact ⟨z,h.1⟩

theorem Frame.terminal_edge_count (P : Frame T v)
    (parent : ∀ x y,P.active x=false→T.graph.Adj x y→y=P.parent x) :
    (T.graph.edges.filter (fun e => !P.internalEdge e)).length=P.pending.length := by
  let U := T.graph.edges.filter (fun e => !P.internalEdge e)
  have nd : (U.map P.owner).Nodup := List.pairwise_map.mpr
    ((T.graph.nodup.filter _).imp_of_mem (by
      intro e f em fm ne en
      have em' := List.mem_filter.mp em
      have fm' := List.mem_filter.mp fm
      have a := P.owner_name parent ((by simpa only [Bool.not_eq_true'] using em'.2)) em'.1
      have b := P.owner_name parent ((by simpa only [Bool.not_eq_true'] using fm'.2)) fm'.1
      apply ne
      apply Subtype.ext
      rw [a,b,en]))
  have cover (x : Fin T.order) : x∈U.map P.owner ↔ x∈P.pending := by
    constructor
    · intro m
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp m
      exact List.mem_filter.mpr ⟨List.mem_finRange _,(by
        rw [P.owner_false e (by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp em).2)]
        decide)⟩
    · intro h
      have f : P.active x=false := by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp h).2
      obtain ⟨z,e,mem,shape⟩ := P.pending_adj x f
      have nz := P.parentActive x f
      have s := parent x z f ⟨e,mem,shape⟩
      have az : P.active z=true := s ▸ nz
      rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,by simp [Frame.internalEdge,f]⟩,by simp [Frame.owner,f]⟩
      · exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,by simp [Frame.internalEdge,f,az]⟩,by simp [Frame.owner,az]⟩
  have perm := (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange _).filter _)).mpr cover
  simpa only [List.length_map,U,Frame.pending] using perm.length_eq

theorem occurrences_length (F : Family m) : (occurrences F).length=totalEdges F := by
  unfold occurrences totalEdges
  rw [List.length_flatMap,←Orientation.series_map]
  simp only [List.length_map,Tree.size]

theorem before_terminal_budget (P : Frames F v) (Pleaf : LeafEdges P) :
    (oldNames P).length+(requests P).length=totalEdges F := by
  have h := (List.filter_append_perm (internal P) (occurrences F)).length_eq
  rw [List.length_append,occurrences_length] at h
  have a : ((occurrences F).filter (fun o => !internal P o)).length=(requests P).length := by
    unfold occurrences requests
    rw [List.filter_flatMap,List.length_flatMap,List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp only [List.filter_map,List.length_map]
    exact (P i).terminal_edge_count (Pleaf i)
  rw [a] at h
  simpa only [oldNames,List.length_map] using h

end BHPT.Leaf
