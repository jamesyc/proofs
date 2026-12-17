module
public import BHPT.AtomDecompErase
public import BHPT.PathCaseRejoin

@[expose] public section

/-! Each actual path request trims its interiors from original jobs.
Its two endpoint jobs are different, with the inward incident edge
absent and exactly one free collar edge retained on each side. -/
namespace BHPT.AtomPrep
open PathCase
variable {T : Tree} {K k : Nat}

/-- Recover the unique traversed path from the adjacent original sites.
The statement includes every site, not just an endpoint witness. -/
theorem run_trace (L : Run T.graph k) (t : Fin (k+1)) :
    ∃ p : T.graph.Path (L.site 0) (L.site t), ∀ y,
      y∈L.site 0 :: p.tail ↔ ∃ b : Fin (k+1), b.val≤t.val ∧ L.site b=y := by
  suffices ∀ m : Nat, ∀ u : Fin (k+1), u.val=m →
      ∃ p : T.graph.Path (L.site 0) (L.site u), ∀ y,
        y∈L.site 0 :: p.tail ↔ ∃ b : Fin (k+1), b.val≤u.val ∧ L.site b=y from this _ t rfl
  intro m
  induction m with
  | zero =>
    intro u h
    have eq : u=0 := Fin.ext h
    subst u
    refine ⟨Graph.Path.nil _,?_⟩
    intro y
    change (y∈[L.site 0]) ↔ _
    constructor
    · intro p
      exact ⟨0,Nat.le_refl _,(List.mem_singleton.mp p).symm⟩
    · rintro ⟨b,w,rfl⟩
      have z : b=0 := Fin.ext (Nat.eq_zero_of_le_zero w)
      rw [z]
      exact List.mem_singleton.mpr rfl
  | succ m ih =>
    intro u h
    let a : Fin k := ⟨m,by omega⟩
    have d : u=a.succ := Fin.ext h
    rw [d]
    obtain ⟨p,e⟩ := ih a.castSucc rfl
    have n : L.site a.succ∉L.site 0 :: p.tail := by
      intro g
      obtain ⟨b,l,q⟩ := (e _).mp g
      have r := congrArg Fin.val (L.inj q)
      change b.val=a.val+1 at r
      change b.val≤a.val at l
      omega
    refine ⟨p.extend (L.walk a) n,?_⟩
    intro y
    change (y∈(L.site 0 :: p.tail)++[L.site a.succ]) ↔ _
    rw [List.mem_append,e,List.mem_singleton]
    constructor
    · rintro (⟨b,l,w⟩|h)
      · exact ⟨b,Nat.le_trans l (Nat.le_succ a.val),w⟩
      · exact ⟨_,Nat.le_refl _,h.symm⟩
    · rintro ⟨b,l,w⟩
      by_cases e : b=a.succ
      · exact .inr (e ▸ w.symm)
      · have ne : b.val≠a.val+1 := fun m => e (Fin.ext m)
        change b.val≤a.val+1 at l
        exact .inl ⟨b,(show b.val≤a.val from by omega),w⟩

theorem run_split (L : Run T.graph k) (hk : 2≤k)
    (A : OriginalAtom T K) (avoids : ∀ x∈A.free, ¬L.interior x)
    (h : L.site 0∈A.free) : L.site (Fin.last k)∉A.free := by
  intro m
  obtain ⟨p,e⟩ := run_trace L (Fin.last k)
  obtain ⟨q⟩ := A.connected _ h _ m
  let t : Fin (k+1) := ⟨1,by omega⟩
  have z := (e (L.site t)).mpr ⟨t,(show 1≤k from by omega),rfl⟩
  rw [T.acyclic p q.liftInduced] at z
  exact avoids _ (T.graph.inside_of_induced_walk A.free h q.isWalk _ z)
    ⟨t, Nat.zero_lt_succ _, (show 1<k from by omega), rfl⟩

namespace Decomp.Plan
variable (D : Plan T K) {P : BarePacking T} (C : CropPlan P)

noncomputable def barriers := D.topology.skeleton ++ D.topology.newOrder

def Clear : Prop :=
  ∀ a : Fin C.count, hitsBuffer (P.paths (C.source a)) D.barriers=false

theorem bare_free (high : 2≤D.hubCut) (Q : Bare17 T)
    (h : hitsBuffer Q D.barriers=false) (x : Fin 18) (l : 2≤x.val) (r : x.val≤15) :
    Q.label x∉D.topology.anchors := by
  have out : Q.label x∉D.barriers := fun b => Bool.noConfusion
    (h.symm.trans ((hitsBuffer_iff _ _).mpr ⟨x,l,r,b⟩))
  intro a
  rcases List.mem_append.mp a with o|n
  · rcases List.mem_append.mp o with s|p
    · exact out (List.mem_append_left _ s)
    · obtain ⟨z,m,zm⟩ := List.mem_flatMap.mp p
      let R : Run T.graph 17 := ⟨Q.label,Q.distinct,Q.adjacent⟩
      have inside : R.interior (Q.label x) := ⟨x,by omega,by omega,rfl⟩
      obtain ⟨u,eq⟩ := R.adj_internal inside (Q.degreeTwo x)
        (T.graph.adj_symm ((D.sound.pinsExact _ _).mp zm).2.2)
      have deg : T.graph.degree z=2 := by
        rcases eq with e|e
        · exact e.2 ▸ Q.degreeTwo u.succ
        · exact e.1 ▸ Q.degreeTwo u.castSucc
      have heavy := D.hub_iff.mp m
      omega
  · exact out (List.mem_append_right _ n)

theorem available_runs (P : BarePacking T) :
    P.count ≤ (usableIds P D.barriers).length+
      D.topology.skeleton.length+D.topology.newOrder.length := by
  have h := usable_count P D.barriers
  unfold barriers at h ⊢
  rw [List.length_append] at h
  omega

theorem select_runs (r : Nat) (kind : Fin r → CropKind)
    (stock : r + D.topology.skeleton.length + D.topology.newOrder.length ≤ P.count) :
    ∃ C : CropPlan P, D.Clear C ∧ ∃ e : C.count=r, ∀ i,C.kind i=kind (Fin.cast e i) := by
  have h := D.available_runs P
  have u : r≤(usableIds P D.barriers).length := by omega
  exact ⟨usablePlan P D.barriers r kind u,usablePlan_buffer P D.barriers r kind u,rfl,fun _ => rfl⟩

theorem request_free (high : 2≤D.hubCut) (h : D.Clear C) (a) (p) :
    (C.request a).site p∉D.topology.anchors :=
  D.bare_free high _ (h a) ((C.kind a).embed p) (by have := (C.kind a).embed_buffered p;omega) (by have := (C.kind a).embed_buffered p;omega)

noncomputable def cut (high : 2≤D.hubCut) (clear : D.Clear C) :
    Erasure D.topology where
  root := D.root
  source := D.sound
  rooted := D.anchor_mem.mpr D.partition.root
  uncut := rfl
  out := C.cutInterior
  safe := by
    rintro _ ⟨a,p,_,_,rfl⟩
    exact D.request_free C high clear a p

theorem keeps_collar (a : Fin C.count) (x : Fin 18)
    (outside : x.val+1=(C.kind a).offset ∨
      (C.kind a).offset+(C.kind a).length+1=x.val) :
    ¬C.cutInterior ((P.paths (C.source a)).label x) := by
  rintro ⟨b,u,_,_,e⟩
  change (P.paths (C.source b)).label ((C.kind b).embed u)=_ at e
  by_cases z : a=b
  · subst b
    have v := congrArg Fin.val ((P.paths (C.source a)).distinct e)
    change (C.kind a).offset+u.val=x.val at v
    omega
  · exact P.vertexDisjoint (fun h => z (C.unique h.symm)) _ _ e

end Decomp.Plan

namespace Erasure
variable {D : AnchorTopology T K} (B : Erasure D)

/-- This is a genuine leaf of a residual ordinary component, not
necessarily a leaf in the original tree. Degrees are stated on all
remaining vertices (including attached anchors). -/
def EndSite (x : Fin T.order) (A : OriginalAtom T K) : Prop :=
  A∈B.jobs ∧ x∈A.free ∧
    ∃ y∈A.free,T.graph.Adj x y ∧ ∀ z, T.graph.Adj x z → ¬B.out z → z=y

theorem endpoint {x y w : Fin T.order} (d : T.graph.degree x=2)
    (live : x∉D.anchors ∧ ¬B.out x) (e : T.graph.Adj x y)
    (stay : y∉D.anchors ∧ ¬B.out y) (f : T.graph.Adj x w) (erase : B.out w) :
    ∃ A,B.EndSite x A := by
  obtain ⟨A,m,a⟩ := (B.jobs_cover x).mpr (B.ordinary.mpr live)
  refine ⟨A,m,a,y,B.free_step m a e stay,e,?_⟩
  intro z t keep
  by_cases eq : z=y
  · exact eq
  · have yw : y≠w := fun v => stay.2 (v.symm ▸ erase)
    have wz : w≠z := fun v => keep (v ▸ erase)
    have h := T.graph.degree_three_of_distinct_neighbors e f t yw (Ne.symm eq) wz
    omega

end Erasure

namespace Decomp.Plan
variable (D : Plan T K) {P : BarePacking T} (C : CropPlan P)

theorem separated_endpoints (high : 2≤D.hubCut) (clear : D.Clear C) (a : Fin C.count) :
    ∃ A B, (D.cut C high clear).EndSite ((C.request a).site 0) A ∧
      (D.cut C high clear).EndSite ((C.request a).site (Fin.last (C.kind a).length)) B ∧
      A≠B := by
  let U := D.cut C high clear
  let L := C.request a
  let k := (C.kind a).length
  let Q := P.paths (C.source a)
  have hk : 2≤k := (C.kind a).length_ge_two
  obtain ⟨b,c,bl,br,cl,cr,bx,cx,e,f⟩ := crop_collar Q (C.kind a)
  let tail : Fin k := ⟨k-1,by omega⟩
  let head : Fin k := ⟨0,by omega⟩
  have adj : T.graph.Adj (L.site (Fin.last k)) (L.site tail.castSucc) := by
    have z : tail.succ=Fin.last k := Fin.ext (show k-1+1=k by omega)
    rw [←z]
    exact T.graph.adj_symm (L.walk tail)
  obtain ⟨A,p⟩ := U.endpoint (crop_degree_two Q (C.kind a) 0)
    ⟨D.request_free C high clear a 0,(C.keeps_endpoints a).1⟩
    (T.graph.adj_symm e) ⟨D.bare_free high Q (clear a) b bl br,
      keeps_collar C a b (.inl bx)⟩ (L.walk head)
    ⟨a,head.succ,Nat.zero_lt_succ _,(show 1<k by omega),rfl⟩
  obtain ⟨B,q⟩ := U.endpoint (crop_degree_two Q (C.kind a) (Fin.last k))
    ⟨D.request_free C high clear a _,(C.keeps_endpoints a).2⟩ f
    ⟨D.bare_free high Q (clear a) c cl cr, keeps_collar C a c (.inr cx)⟩ adj
    ⟨a,tail.castSucc,(show 0<k-1 by omega),(show k-1<k by omega),rfl⟩
  refine ⟨A,B,p,q,?_⟩
  intro eq
  exact run_split L hk A (fun _ h t => (U.live p.1 h).2 ⟨a,t⟩) p.2.1 (eq.symm ▸ q.2.1)

end Decomp.Plan
end BHPT.AtomPrep
