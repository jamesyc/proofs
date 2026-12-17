module
public import BHPT.SmallCoreRefine
public import BHPT.SmallCoreSingleJoin

@[expose] public section

/-! Graph maps along genuine vertex injections, with connected paths
transported in both directions on the image and no extra path added
outside that image. -/
namespace BHPT.SmallCore

variable {v w : Nat} (f : Edge.Embedding v w)

def labels : List (Fin w) := (List.finRange v).map f.toFun

theorem mem_labels (x : Fin w) : x∈labels f ↔ ∃ y, f.toFun y=x := by
  simp [labels]

def relabel (G : Graph v) : Graph w where
  edges := G.edges.map (Edge.map f)
  nodup := List.pairwise_map.mpr (G.nodup.imp (fun ne h => ne (Leaf.map_edge_inj f h)))

variable (G : Graph v)

theorem relabel_adj (a b : Fin w) : (relabel f G).Adj a b ↔
    ∃ x y, f.toFun x=a ∧ f.toFun y=b ∧ G.Adj x y := by
  constructor
  · rintro ⟨h,hm,hab⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases GuestEmbedding.map_endpoints f e with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact ⟨e.low,e.high,lo.symm,hi.symm,e,he,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨e.high,e.low,lo.symm,hi.symm,e,he,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨e.high,e.low,hi.symm,lo.symm,e,he,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨e.low,e.high,hi.symm,lo.symm,e,he,.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨a,b,rfl,rfl,e,he,hab⟩
    refine ⟨Edge.map f e,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases GuestEmbedding.map_endpoints f e with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact .inl ⟨lo.symm,hi.symm⟩
    · exact .inr ⟨hi.symm,lo.symm⟩
    · exact .inr ⟨hi.symm,lo.symm⟩
    · exact .inl ⟨lo.symm,hi.symm⟩

theorem relabel_image (e : Edge w) (he : e∈(relabel f G).edges) :
    e.low∈labels f ∧ e.high∈labels f := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp he
  rcases GuestEmbedding.map_endpoints f g with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact ⟨(mem_labels f _).mpr ⟨g.low,lo.symm⟩,
      (mem_labels f _).mpr ⟨g.high,hi.symm⟩⟩
  · exact ⟨(mem_labels f _).mpr ⟨g.high,lo.symm⟩,
      (mem_labels f _).mpr ⟨g.low,hi.symm⟩⟩

private theorem map_walk {x : Fin v} {L : List (Fin v)} (h : G.walk x L) :
    (relabel f G).walk (f.toFun x) (L.map f.toFun) := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih => exact ⟨(relabel_adj f G _ _).mpr ⟨x,y,rfl,rfl,h.1⟩,ih h.2⟩

def mapSimple {x y : Fin v} (p : G.Path x y) :
    (relabel f G).Path (f.toFun x) (f.toFun y) where
  tail := p.tail.map f.toFun
  isWalk := map_walk f G p.isWalk
  endpoint := by
    change ((x::p.tail).map f.toFun).getLast? = some (f.toFun y)
    rw [List.getLast?_map,p.endpoint]
    rfl
  distinct := List.pairwise_map.mpr
    (p.distinct.imp (fun ne eq => ne (f.injective eq)))

noncomputable def backward (default : Fin v) (x : Fin w) : Fin v := by
  classical
  exact if h : x∈labels f then Classical.choose ((mem_labels f _).mp h) else default

theorem backward_spec (default : Fin v) {x : Fin w} (h : x∈labels f) :
    f.toFun (backward f default x)=x := by
  unfold backward
  rw [dite_eq_left h]
  exact Classical.choose_spec ((mem_labels f _).mp h)

theorem backward_map (default x : Fin v) :
    backward f default (f.toFun x) = x :=
  f.injective (backward_spec f default ((mem_labels f _).mpr ⟨x,rfl⟩))

theorem walk_in_image {x : Fin w} {L : List (Fin w)}
    (hx : x∈labels f) (h : (relabel f G).walk x L) :
    ∀ z∈x::L, z∈labels f := by
  induction L generalizing x with
  | nil =>
    intro z hz
    have e : z=x := by simpa using hz
    exact e.symm ▸ hx
  | cons y L ih =>
    obtain ⟨_,b,_,by',_⟩ := (relabel_adj f G x y).mp h.1
    have im := (mem_labels f _).mpr ⟨b,by'⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact ih im h.2 z hz

theorem backward_walk (default : Fin v) {x : Fin w} {L : List (Fin w)}
    (h : (relabel f G).walk x L) :
    G.walk (backward f default x) (L.map (backward f default)) := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih =>
    obtain ⟨a,b,hxa,hyb,ab⟩ := (relabel_adj f G x y).mp h.1
    refine ⟨?_,ih h.2⟩
    rw [← hxa,← hyb,backward_map,backward_map]
    exact ab

noncomputable def backwardSimple (default : Fin v) {x y : Fin w}
    (p : (relabel f G).Path x y) (hx : x∈labels f) :
    G.Path (backward f default x) (backward f default y) where
  tail := p.tail.map (backward f default)
  isWalk := backward_walk f G default p.isWalk
  endpoint := by
    change ((x::p.tail).map (backward f default)).getLast? = some (backward f default y)
    rw [List.getLast?_map,p.endpoint]
    rfl
  distinct := by
    have all := walk_in_image f G hx p.isWalk
    change ((x::p.tail).map (backward f default)).Nodup
    apply List.pairwise_map.mpr
    exact p.distinct.imp_of_mem (fun {a b} ha hb ne eq => ne (by
      have h := congrArg f.toFun eq
      rw [backward_spec f default (all a ha),backward_spec f default (all b hb)] at h
      exact h))

theorem reimage_tail (default : Fin v) {x y : Fin w}
    (p : (relabel f G).Path x y) (hx : x∈labels f) :
    ((backwardSimple f G default p hx).tail.map f.toFun) = p.tail := by
  change (p.tail.map (backward f default)).map f.toFun = _
  rw [List.map_map]
  calc
    _ = p.tail.map id := by
      apply List.map_congr_left
      intro x hx'
      exact backward_spec f default
        (walk_in_image f G hx p.isWalk x (List.mem_cons_of_mem _ hx'))
    _ = _ := List.map_id _

theorem relabel_acyclic (default : Fin v) (a : G.acyclic) :
    (relabel f G).acyclic := by
  intro x y p q
  by_cases hx : x∈labels f
  · have e := a (backwardSimple f G default p hx) (backwardSimple f G default q hx)
    have t := congrArg (List.map f.toFun) e
    rwa [reimage_tail f G default p hx,reimage_tail f G default q hx] at t
  · have noTail (s : (relabel f G).Path x y) : s.tail=[] := by
      cases eq : s.tail with
      | nil => rfl
      | cons u L =>
        have h := s.isWalk
        rw [eq] at h
        obtain ⟨z,_,eq,_,_⟩ := (relabel_adj f G x u).mp h.1
        exact False.elim (hx ((mem_labels f _).mpr ⟨z,eq⟩))
    rw [noTail p,noTail q]

theorem relabel_connected (a : G.connected) (x y : Fin w)
    (hx : x∈labels f) (hy : y∈labels f) : Nonempty ((relabel f G).Path x y) := by
  obtain ⟨a',rfl⟩ := (mem_labels f _).mp hx
  obtain ⟨b',rfl⟩ := (mem_labels f _).mp hy
  obtain ⟨p⟩ := a a' b'
  exact ⟨mapSimple f G p⟩

end BHPT.SmallCore
