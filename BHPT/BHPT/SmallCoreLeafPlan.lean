module
public import BHPT.SmallCoreGalvinPay
public import BHPT.SmallCoreForestPay

@[expose] public section

/-! Original leaf-slot rejoin for C. Multiple pending leaves may have
the same original parent. Each leaf has its own literal request ID. -/
namespace BHPT.SmallCore.MultiLeaf

structure Frame (T : Tree) (H : Graph w) where
  live : List (Fin T.order)
  pending : List (Fin T.order)
  placed : PartialEmbedding T.graph H live
  pendingND : pending.Nodup
  separate : ∀ x∈live,x∉pending
  cover : ∀ x,x∈live ∨ x∈pending
  parent : Fin T.order→Fin T.order
  parentLive : ∀ x∈pending,parent x∈live
  parentEdge : ∀ x∈pending,T.graph.Adj x (parent x)
  onlyParent : ∀ x∈pending,∀ y,T.graph.Adj x y→y=parent x

namespace Frame

variable {T : Tree} {H : Graph w} (P : Frame T H)

def labelImage (head : {x : Fin T.order // x∈P.pending}→Fin w) (x : Fin T.order) : Fin w :=
  if h : x∈P.pending then head ⟨x,h⟩ else P.placed.image x

theorem image_live (head : {x : Fin T.order // x∈P.pending}→Fin w) {x : Fin T.order}
    (h : x∈P.live) : P.labelImage head x=P.placed.image x := by
  simp [labelImage,P.separate x h]

theorem image_pending (head : {x : Fin T.order // x∈P.pending}→Fin w) {x : Fin T.order}
    (h : x∈P.pending) : P.labelImage head x=head ⟨x,h⟩ := by
  simp [labelImage,h]

/-- Glue actual pendant vertices to the native original graph.
No distinct-parent assumption is required. -/
def extend (head : {x : Fin T.order // x∈P.pending}→Fin w)
    (unique : ∀ {a b}, head a=head b→a=b)
    (outside : ∀ a, ∀ x∈P.live,head a≠P.placed.image x)
    (edge : ∀ a,H.Adj (P.placed.image (P.parent a.val)) (head a)) :
    PartialEmbedding T.graph H (List.finRange T.order) where
  image := P.labelImage head
  injectiveOn := by
    intro x y _ _ e
    rcases P.cover x with hx | hx <;> rcases P.cover y with hy | hy
    · rw [P.image_live head hx,P.image_live head hy] at e
      exact P.placed.injectiveOn hx hy e
    · rw [P.image_live head hx,P.image_pending head hy] at e
      exact False.elim (outside ⟨y,hy⟩ x hx e.symm)
    · rw [P.image_pending head hx,P.image_live head hy] at e
      exact False.elim (outside ⟨x,hx⟩ y hy e)
    · rw [P.image_pending head hx,P.image_pending head hy] at e
      exact congrArg Subtype.val (unique e)
  adjacent := by
    intro x y _ _ e
    rcases P.cover x with hx | hx <;> rcases P.cover y with hy | hy
    · rw [P.image_live head hx,P.image_live head hy]
      exact P.placed.adjacent hx hy e
    · have same := P.onlyParent y hy x (T.graph.adj_symm e)
      rw [P.image_live head hx,P.image_pending head hy,same]
      exact edge ⟨y,hy⟩
    · have same := P.onlyParent x hx y e
      rw [P.image_pending head hx,P.image_live head hy,same]
      exact H.adj_symm (edge ⟨x,hx⟩)
    · have py := P.parentLive x hx
      have same := P.onlyParent x hx y e
      exact False.elim (P.separate y (same.symm ▸ py) hy)

end Frame

abbrev Frames (F : Family m) (H : Graph w) := (i : Fin m)→Frame (F i) H

variable {F : Family m} {H : Graph w} (P : Frames F H)

def tape : List (Site F) :=
  (List.finRange m).flatMap fun i => (P i).pending.map fun x => ⟨i,x⟩

theorem on_tape {u : Site F} : u∈tape P ↔ u.2 ∈ (P u.1).pending := by
  obtain ⟨i,x⟩ := u
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hj
    have ij : j=i := congrArg Sigma.fst eq
    subst j
    cases eq
    exact hy
  · intro h
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,h,rfl⟩⟩

theorem tape_nodup : (tape P).Nodup := by
  unfold tape
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (fun e => (⟨i,e⟩ : Site F)) (fun _ _ ne eq => by
      cases eq; exact ne rfl) (P i).pendingND
  · exact (List.nodup_finRange m).imp (fun {i j} hn x hx y hy eq => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact hn (congrArg Sigma.fst eq))

def atCopy (e : Fin (tape P).length) : Site F := (tape P).get e

theorem atCopy_pending (e : Fin (tape P).length) : (atCopy P e).2∈(P (atCopy P e).1).pending :=
  (on_tape P).mp (List.get_mem _ e)

theorem atCopy_injective {e f : Fin (tape P).length} (same : atCopy P e=atCopy P f) : e=f := by
  apply Fin.ext
  exact (tape_nodup P).eq_of_getElem_eq e.isLt f.isLt same

noncomputable def identify {i : Fin m} {x : Fin (F i).order} (h : x∈(P i).pending) :
    Fin (tape P).length := Classical.choose (List.get_of_mem ((on_tape P (u:=⟨i,x⟩)).mpr h))

theorem identify_site {i : Fin m} {x : Fin (F i).order} (h : x∈(P i).pending) :
    atCopy P (identify P h)=⟨i,x⟩ :=
  Classical.choose_spec (List.get_of_mem ((on_tape P (u:=⟨i,x⟩)).mpr h))

def tailOf (e : Fin (tape P).length) : Fin w :=
  let s := atCopy P e
  (P s.1).placed.image ((P s.1).parent s.2)

theorem identify_tail {i : Fin m} {x : Fin (F i).order} (h : x∈(P i).pending) :
    tailOf P (identify P h)=(P i).placed.image ((P i).parent x) := by
  unfold tailOf
  rw [identify_site P h]

/-- Preserve each real original leaf as a different request even when
both of its endpoint classes (guest and physical parent) repeat. -/
def copies : BipartiteCopies m w (tape P).length :=
  ⟨fun e => (atCopy P e).1,tailOf P⟩

theorem copies_guest {i : Fin m} {x : Fin (F i).order} (h : x∈(P i).pending) :
    (copies P).left (identify P h)=i := congrArg Sigma.fst (identify_site P h)

theorem copies_tail {i : Fin m} {x : Fin (F i).order} (h : x∈(P i).pending) :
    (copies P).right (identify P h)=(P i).placed.image ((P i).parent x) :=
  identify_tail P h

variable {R : Graph w} {allowed : Fin (tape P).length→List (Fin w)}
variable (B : BipartiteCopies.LeafBill (copies P) R allowed)

noncomputable def headFor (i : Fin m) (x : {x : Fin (F i).order // x∈(P i).pending}) : Fin w :=
  B.head (identify P x.property)

theorem headFor_injective (i : Fin m) {x y : {x : Fin (F i).order // x∈(P i).pending}}
    (same : headFor P B i x=headFor P B i y) : x=y := by
  have g : (copies P).left (identify P x.property)=(copies P).left (identify P y.property) := by
    rw [copies_guest P x.property,copies_guest P y.property]
  have copy := B.new_guest_label _ _ g same
  have source : (⟨i,x.val⟩ : Site F)=⟨i,y.val⟩ :=
    (identify_site P x.property).symm.trans ((congrArg (atCopy P) copy).trans (identify_site P y.property))
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj source).2)

/-- Map a physical residual leaf bill back to each exact original
pending label, retaining all previously embedded labels. -/
noncomputable def originalEmbeddings (inside : R.edges⊆H.edges)
    (unused : ∀ i (x : {x : Fin (F i).order // x∈(P i).pending}), ∀ y∈(P i).live,
      headFor P B i x≠(P i).placed.image y) :
    (i : Fin m)→Edge.Embedding (F i).order w := by
  intro i
  apply ((P i).extend (headFor P B i) (headFor_injective P B i) (unused i) ?_).toFull
    (fun x => List.mem_finRange x)
  intro x
  have image := B.adjacent (identify P x.property)
  rw [copies_tail P x.property] at image
  obtain ⟨e,he,pair⟩ := image
  exact ⟨e,inside he,pair⟩

end BHPT.SmallCore.MultiLeaf
