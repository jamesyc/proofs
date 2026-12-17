module
public import BHPT.AtomDecompBudget

@[expose] public section

namespace BHPT.AtomPrep

variable {T : Tree} {K : Nat} {D : AnchorTopology T K}

/-- A cut chooses actual tips, never substitutes new vertices, and
records one and only one selected tip at each designated parent. -/
structure LeafCut (D : AnchorTopology T K) where
  source : D.Sound
  uncut : D.terminal=[]
  leaves : List (Fin T.order)
  parent : Fin T.order → Fin T.order
  distinct : leaves.Nodup
  ordinary : ∀ x∈leaves,x∉D.anchors
  active : ∀ x∈leaves,parent x∉leaves
  edge : ∀ x∈leaves,T.graph.Adj x (parent x)
  only : ∀ x∈leaves,∀ y,T.graph.Adj x y→y=parent x
  unique : ∀ x∈leaves,∀ y∈leaves,parent x=parent y→x=y

namespace LeafCut

variable (C : LeafCut D) {x y : Fin T.order}
variable (A : OriginalAtom T K)

def remaining := A.free.filter (fun x => decide (x∉C.leaves))

@[simp] theorem mem_remaining : x∈C.remaining A ↔ x∈A.free ∧ x∉C.leaves := by
  simp [remaining]

theorem walk_stays {x : Fin T.order} {L : List (Fin T.order)}
    (start : x∈C.remaining A) (finish : Graph.endFrom x L ∈ C.remaining A)
    (walk : (T.graph.induce A.free).walk x L) (nodup : (x::L).Nodup) :
    (T.graph.induce (C.remaining A)).walk x L := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih =>
    have e := (T.graph.adj_induce _).mp walk.1
    have hy : y∈C.remaining A := by
      cases L with
      | nil => exact finish
      | cons z L =>
        apply (C.mem_remaining A).mpr
        refine ⟨e.2.2,?_⟩
        intro leaf
        have ex := C.only y leaf x (T.graph.adj_symm e.1)
        have ez := C.only y leaf z ((T.graph.adj_induce _).mp walk.2.1).1
        have ne : x≠z := fun h => (List.nodup_cons.mp nodup).1
          (h.symm ▸ (by simp : z∈y::z::L))
        exact ne (ex.trans ez.symm)
    exact ⟨(T.graph.adj_induce _).mpr ⟨e.1,start,hy⟩,
      ih hy finish walk.2 (List.nodup_cons.mp nodup).2⟩

theorem connected (a : x∈C.remaining A) (b : y∈C.remaining A) :
    Nonempty ((T.graph.induce (C.remaining A)).Path x y) := by
  obtain ⟨p⟩ := A.connected x ((C.mem_remaining A).mp a).1 y ((C.mem_remaining A).mp b).1
  have ey := Option.some.inj ((Graph.getLast?_eq_endFrom x p.tail).symm.trans p.endpoint)
  exact ⟨⟨p.tail,C.walk_stays A a (ey.symm ▸ b) p.isWalk p.distinct,p.endpoint,p.distinct⟩⟩

/-- A tip incident to a fixed site can only occur in a one-site
component. No retained component loses a boundary edge. -/
theorem isolated {p} (hp : p∈A.fixed) (a : x∈A.free) (e : T.graph.Adj p x)
    (leaf : x∈C.leaves) (b : y∈A.free) : y=x := by
  obtain ⟨path⟩ := A.connected x a y b
  cases eq : path.tail with
  | nil =>
    have t := path.endpoint
    rw [eq] at t
    exact (Option.some.inj t).symm
  | cons z L =>
    have w := path.isWalk
    rw [eq] at w
    have em := (T.graph.adj_induce _).mp w.1
    have pz := (C.only _ leaf _ (T.graph.adj_symm e)).trans (C.only _ leaf _ em.1).symm
    exact False.elim (A.fresh z em.2.2 (pz ▸ hp))

def cut (live : 0<(C.remaining A).length) : OriginalAtom T K where
  free := C.remaining A
  fixed := A.fixed
  freeDistinct := A.freeDistinct.filter _
  fixedDistinct := A.fixedDistinct
  fresh x hx := A.fresh x ((C.mem_remaining A).mp hx).1
  positive := live
  small := Nat.le_trans (List.length_filter_le _ _) A.small
  boundary := A.boundary
  connected _ a _ b := C.connected A a b
  contact := by
    intro p hp
    obtain ⟨x,a,e⟩ := A.contact p hp
    refine ⟨x,(C.mem_remaining A).mpr ⟨a,?_⟩,e⟩
    intro leaf
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos live
    obtain ⟨b,out⟩ := (C.mem_remaining A).mp hy
    exact out ((C.isolated A hp a e leaf b).symm ▸ leaf)
  single p hp _ hx _ hy e f := A.single p hp _ ((C.mem_remaining A).mp hx).1
    _ ((C.mem_remaining A).mp hy).1 e f

def live := D.atoms.filter fun A => decide (0<(C.remaining A).length)

theorem mem_live {B : OriginalAtom T K} : B∈C.live ↔ B∈D.atoms ∧ 0<(C.remaining B).length := by
  simp [live]

def jobs := C.live.attach.map (fun A =>
  C.cut A.val ((C.mem_live.mp A.property).2))

theorem mem_cut (a : A∈D.atoms) (l : 0<(C.remaining A).length) : C.cut A l∈C.jobs :=
  List.mem_map.mpr ⟨⟨A,C.mem_live.mpr ⟨a,l⟩⟩,List.mem_attach _ _,rfl⟩

theorem origin {B} (h : B∈C.jobs) :
    ∃ A∈D.atoms,∃ l : 0<(C.remaining A).length,C.cut A l=B := by
  obtain ⟨⟨A,h⟩,_,e⟩ := List.mem_map.mp h
  exact ⟨A,(C.mem_live.mp h).1,_,e⟩

theorem jobs_nodup : C.jobs.Nodup := by
  unfold jobs List.Nodup
  apply List.pairwise_map.mpr
  have nd := Decomp.attach_nd (show C.live.Nodup from C.source.atomsDistinct.filter _)
  refine nd.imp ?_
  intro a b ne e
  have u := C.mem_live.mp a.property
  have v := C.mem_live.mp b.property
  have eq : C.remaining a.val=C.remaining b.val := congrArg OriginalAtom.free e
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos u.2
  have hy := (C.mem_remaining b.val).mp (eq ▸ hx)
  exact ne (Subtype.ext (C.source.freeUnique _ u.1 _ v.1 x ((C.mem_remaining _).mp hx).1 hy.1))

def result : AnchorTopology T K := {D with atoms:=C.jobs,terminal:=C.leaves,parent:=C.parent}

theorem span : C.result.Spanned x y ↔ D.Spanned x y := by
  constructor
  · rintro ⟨e,B,m,xh,yh⟩
    obtain ⟨A,h,l,rfl⟩ := C.origin m
    exact ⟨e,A,h,xh,yh⟩
  · rintro ⟨e,A,m,xh,yh⟩
    obtain ⟨z,hz,ad⟩ := A.contact x xh
    have l : 0<(C.remaining A).length := by
      refine List.length_pos_of_mem (a := z) ((C.mem_remaining A).mpr ⟨hz,?_⟩)
      intro leaf
      obtain ⟨w,hw,b⟩ := A.contact y yh
      have wz := C.isolated A xh hz ad leaf hw
      subst w
      exact e ((C.only _ leaf _ (T.graph.adj_symm ad)).trans
        (C.only _ leaf _ (T.graph.adj_symm b)).symm)
    exact ⟨e,C.cut A l,C.mem_cut A m l,xh,yh⟩

theorem sound : C.result.Sound where
  hubsDistinct := C.source.hubsDistinct
  hubsInside := C.source.hubsInside
  anchorsDistinct := C.source.anchorsDistinct
  pinsExact := C.source.pinsExact
  pinsPendant := C.source.pinsPendant
  terminalsDistinct := C.distinct
  terminalFree := C.ordinary
  parentActive := C.active
  parentEdge := C.edge
  parentOnly := C.only
  parentUnique := C.unique
  atomsDistinct := C.jobs_nodup
  freeCover := by
    intro x
    constructor
    · rintro ⟨B,b,hx⟩
      obtain ⟨A,a,l,rfl⟩ := C.origin b
      obtain ⟨xh,out⟩ := (C.mem_remaining A).mp hx
      exact ⟨((C.source.freeCover _).mp ⟨A,a,xh⟩).1,out⟩
    · rintro ⟨out,active⟩
      obtain ⟨A,a,hx⟩ := (C.source.freeCover x).mpr ⟨out,by simp [C.uncut]⟩
      have rem := (C.mem_remaining A).mpr ⟨hx,active⟩
      have l := List.length_pos_of_mem rem
      exact ⟨C.cut A l,C.mem_cut A a l,rem⟩
  freeUnique := by
    intro B b Q q x u v
    obtain ⟨A,a,l,rfl⟩ := C.origin b
    obtain ⟨P,p,s,rfl⟩ := C.origin q
    have eq := C.source.freeUnique _ a _ p x ((C.mem_remaining _).mp u).1
      ((C.mem_remaining _).mp v).1
    subst P
    rfl
  boundaryRole := by
    intro B b p m
    obtain ⟨A,a,l,rfl⟩ := C.origin b
    exact C.source.boundaryRole _ a p m
  freeEdges := by
    intro B b x u y e out
    obtain ⟨A,a,l,rfl⟩ := C.origin b
    exact (C.source.freeEdges A a x ((C.mem_remaining A).mp u).1 y e (by simp [C.uncut])).imp_left
      (fun h => (C.mem_remaining A).mpr ⟨h,out⟩)
  noOldSpan := fun x a y b s => C.source.noOldSpan x a y b (C.span.mp s)
  directExact := C.source.directExact
  bridgeExact := by
    intro a p
    rw [C.span]
    exact C.source.bridgeExact a p
  earlierDistinct := C.source.earlierDistinct
  earlierSmall := C.source.earlierSmall
  meeting := C.source.meeting

theorem meetings (h : D.MeetingOlder) : C.result.MeetingOlder := h

end LeafCut
end BHPT.AtomPrep
