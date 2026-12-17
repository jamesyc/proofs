module
public import BHPT.SmallCoreForestPay
public import BHPT.SmallCoreRowHall

@[expose] public section

/-! Install an actual Hall-assigned matching into the missing original
induced slots. The only edges checked at installation are the slot
edges themselves and the real crossing incidences to the old image. -/
namespace BHPT.SmallCore
namespace SlotJoin

def vertices (L : List (Edge v)) : List (Fin v) :=
  L.flatMap fun e => [e.low,e.high]

theorem mem_vertices {L : List (Edge v)} {x : Fin v} :
    x∈vertices L ↔ ∃ e∈L, endpoint e x := by
  simp only [vertices,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,endpoint]

theorem vertices_length (L : List (Edge v)) : (vertices L).length=2*L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change ([e.low,e.high]++vertices L).length=2*(e::L).length
    rw [List.length_append,ih]
    change 2+2*L.length=2*(L.length+1)
    omega


theorem slot_unique {T : Tree} {D : Nat} {L : List (Edge T.order)} (slots : InducedSlots T D L)
    {x : Fin T.order} {e f : Edge T.order} (he : e∈L) (hf : f∈L)
    (xe : endpoint e x) (xf : endpoint f x) : e=f := by
  by_cases equal : e=f
  · exact equal
  · exact False.elim (slots.separated e he f hf equal ⟨x,x,xe,xf,.inl rfl⟩)

theorem original_distinct_slot_nonadjacent {T : Tree} {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) {x y : Fin T.order} {e f : Edge T.order}
    (he : e∈L) (hf : f∈L) (distinct : e≠f)
    (xe : endpoint e x) (yf : endpoint f y) : ¬T.graph.Adj x y :=
  fun adjacent => slots.separated e he f hf distinct ⟨x,y,xe,yf,.inr adjacent⟩

/-- The selected slot exists by original vertex membership and is
uniquely determined whenever the source edges are induced slots. -/
noncomputable def whichSlot {L : List (Edge v)} {x : Fin v} (h : x∈vertices L) :
    {e : Edge v // e∈L} :=
  ⟨Classical.choose (mem_vertices.mp h),(Classical.choose_spec (mem_vertices.mp h)).1⟩

theorem whichSlot_endpoint {L : List (Edge v)} {x : Fin v} (h : x∈vertices L) :
    endpoint (whichSlot h).val x := (Classical.choose_spec (mem_vertices.mp h)).2

theorem whichSlot_eq {T : Tree} {D : Nat} {L : List (Edge T.order)} (slots : InducedSlots T D L)
    {x : Fin T.order} (h : x∈vertices L) (e : {e : Edge T.order // e∈L})
    (xe : endpoint e.val x) : whichSlot h=e :=
  Subtype.ext (slot_unique slots (whichSlot h).property e.property (whichSlot_endpoint h) xe)

/-- Exact local compatibility, tested on the actual host graph, with
canonical orientation of the source and row edge. -/
def Compatible {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (e : Edge v) (g : Edge w) : Prop :=
  g∈H.edges ∧
    (∀ x∈old,G.Adj e.low x → H.Adj g.low (f.image x)) ∧
    (∀ x∈old,G.Adj e.high x → H.Adj g.high (f.image x))

def physicalMatching (R : List (Edge w)) : Prop :=
  ∀ e∈R, ∀ f∈R, ∀ a, endpoint e a → endpoint f a → e=f

noncomputable def image {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) {L : List (Edge v)} {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) (x : Fin v) : Fin w := by
  classical
  exact if hx : x∈vertices L then
    let e := whichSlot hx
    if x=e.val.low then (assignment.pick e).low else (assignment.pick e).high
  else f.image x

theorem image_old {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) {L : List (Edge v)} {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) {x : Fin v}
    (outside : x∉vertices L) : image f assignment x=f.image x := by
  unfold image
  rw [dite_eq_right outside]

theorem image_low {T : Tree} {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) (e : {e : Edge T.order // e∈L}) :
    image f assignment e.val.low=(assignment.pick e).low := by
  have h : e.val.low∈vertices L := mem_vertices.mpr ⟨e.val,e.property,.inl rfl⟩
  unfold image
  rw [dite_eq_left h]
  dsimp only
  rw [whichSlot_eq slots h e (.inl rfl)]
  simp

theorem image_high {T : Tree} {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) (e : {e : Edge T.order // e∈L}) :
    image f assignment e.val.high=(assignment.pick e).high := by
  have h : e.val.high∈vertices L := mem_vertices.mpr ⟨e.val,e.property,.inr rfl⟩
  unfold image
  rw [dite_eq_left h]
  dsimp only
  rw [whichSlot_eq slots h e (.inr rfl)]
  simp only [ite_eq_right e.val.low_ne_high.symm]

theorem image_endpoint {T : Tree} {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) (e : {e : Edge T.order // e∈L})
    {x : Fin T.order} (hx : endpoint e.val x) :
    endpoint (assignment.pick e) (image f assignment x) := by
  rcases hx with rfl | rfl
  · exact .inl (image_low f slots assignment e)
  · exact .inr (image_high f slots assignment e)

/-- This is an actual extension of the source embedding, including
crossing edges. No successful terminal embedding is assumed. -/
noncomputable def install {T : Tree} {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) (matching : physicalMatching R)
    (sourceSeparate : ∀ x∈old,x∉vertices L)
    (hostSeparate : ∀ x∈old, ∀ e∈R, ¬endpoint e (f.image x)) :
    PartialEmbedding T.graph H (old++vertices L) := by
  let F := image f assignment
  have stays (x : Fin T.order) (hx : x∈old) : F x=f.image x :=
    image_old f assignment (sourceSeparate x hx)
  have toOld (e : {e : Edge T.order // e∈L}) {x y : Fin T.order}
      (hx : endpoint e.val x) (hy : y∈old) (cross : T.graph.Adj x y) :
      H.Adj (F x) (F y) := by
    rw [stays y hy]
    have fit := (assignment.legal e).2
    rcases hx with rfl | rfl
    · rw [show F e.val.low=(assignment.pick e).low from image_low f slots assignment e]
      exact fit.2.1 y hy cross
    · rw [show F e.val.high=(assignment.pick e).high from image_high f slots assignment e]
      exact fit.2.2 y hy cross
  refine ⟨F,?_,?_⟩
  · intro x y hx hy eq
    rcases List.mem_append.mp hx with hx' | hx' <;> rcases List.mem_append.mp hy with hy' | hy'
    · rw [stays _ hx',stays _ hy'] at eq
      exact f.injectiveOn hx' hy' eq
    · exfalso
      let slot := whichSlot hy'
      have e := image_endpoint f slots assignment slot (whichSlot_endpoint hy')
      change endpoint (assignment.pick slot) (F y) at e
      rw [←eq,stays _ hx'] at e
      exact hostSeparate x hx' _ (assignment.legal slot).1 e
    · exfalso
      let slot := whichSlot hx'
      have e := image_endpoint f slots assignment slot (whichSlot_endpoint hx')
      change endpoint (assignment.pick slot) (F x) at e
      rw [eq,stays _ hy'] at e
      exact hostSeparate y hy' _ (assignment.legal slot).1 e
    · let e := whichSlot hx'
      let g := whichSlot hy'
      have ex : endpoint (assignment.pick e) (F x) :=
        image_endpoint f slots assignment e (whichSlot_endpoint hx')
      have ey : endpoint (assignment.pick g) (F y) :=
        image_endpoint f slots assignment g (whichSlot_endpoint hy')
      have same : e=g := assignment.injective
        (matching _ (assignment.legal e).1 _ (assignment.legal g).1 (F x) ex (eq.symm ▸ ey))
      have sx : endpoint e.val x := whichSlot_endpoint hx'
      have sy : endpoint e.val y := same.symm ▸ whichSlot_endpoint hy'
      rcases sx with sx | sx <;> rcases sy with sy | sy
      · exact sx.trans sy.symm
      · exfalso
        rw [sx,sy,show F e.val.low=(assignment.pick e).low from image_low f slots assignment e,
          show F e.val.high=(assignment.pick e).high from image_high f slots assignment e] at eq
        exact (assignment.pick e).low_ne_high eq
      · exfalso
        rw [sx,sy,show F e.val.low=(assignment.pick e).low from image_low f slots assignment e,
          show F e.val.high=(assignment.pick e).high from image_high f slots assignment e] at eq
        exact (assignment.pick e).low_ne_high eq.symm
      · exact sx.trans sy.symm
  · intro x y hx hy edge
    rcases List.mem_append.mp hx with hx' | hx' <;> rcases List.mem_append.mp hy with hy' | hy'
    · rw [stays _ hx',stays _ hy']
      exact f.adjacent hx' hy' edge
    · exact H.adj_symm (toOld (whichSlot hy') (whichSlot_endpoint hy') hx' (T.graph.adj_symm edge))
    · exact toOld (whichSlot hx') (whichSlot_endpoint hx') hy' edge
    · let e := whichSlot hx'
      let g := whichSlot hy'
      have ex : endpoint e.val x := whichSlot_endpoint hx'
      have ey : endpoint g.val y := whichSlot_endpoint hy'
      have same : e.val=g.val := by
        by_cases eq : e.val=g.val
        · exact eq
        · exact False.elim (original_distinct_slot_nonadjacent slots e.property g.property eq ex ey edge)
      have ey' : endpoint e.val y := same.symm ▸ ey
      rcases ex with ex | ex <;> rcases ey' with ey' | ey'
      · exact False.elim (T.graph.adj_ne edge (ex.trans ey'.symm))
      · rw [ex,ey',show F e.val.low=(assignment.pick e).low from image_low f slots assignment e,
          show F e.val.high=(assignment.pick e).high from image_high f slots assignment e]
        exact ⟨assignment.pick e,(assignment.legal e).2.1,.inl ⟨rfl,rfl⟩⟩
      · rw [ex,ey',show F e.val.low=(assignment.pick e).low from image_low f slots assignment e,
          show F e.val.high=(assignment.pick e).high from image_high f slots assignment e]
        exact ⟨assignment.pick e,(assignment.legal e).2.1,.inr ⟨rfl,rfl⟩⟩
      · exact False.elim (T.graph.adj_ne edge (ex.trans ey'.symm))

end SlotJoin
end BHPT.SmallCore
