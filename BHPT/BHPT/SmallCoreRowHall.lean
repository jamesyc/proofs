module
public import BHPT.SmallCoreExpansion

@[expose] public section

/-! The last deterministic step of Aggregate-core §5.2: a small list
of difficult physical row edges is assigned to reserve slots first;
the residual relation then satisfies Hall by its two actual degree
margins. -/
namespace BHPT.SmallCore.RowHall

universe u v
variable {α : Type u} {β : Type v}

def eligible (B : List β) (r : α → β → Prop) [DecidableRel r] (x : α) : List β :=
  B.filter (fun y => decide (r x y))

def rowMissing (B : List β) (r : α → β → Prop) [DecidableRel r] (x : α) : List β :=
  B.filter (fun y => !decide (r x y))

def slotMissing (A : List α) (r : α → β → Prop) [DecidableRel r] (y : β) : List α :=
  A.filter (fun x => !decide (r x y))

private theorem row_partition (B : List β) (r : α → β → Prop) [DecidableRel r] (x : α) :
    (eligible B r x).length + (rowMissing B r x).length = B.length :=
  Graph.length_filter_split _ _

private theorem eligible_neighbor (B : List β) (r : α → β → Prop) [DecidableRel r]
    {x : α} {S : List α} (he : x∈S) : eligible B r x ⊆ Hall.neighbors r S B := by
  intro y hy
  obtain ⟨avail,rel⟩ := List.mem_filter.mp hy
  exact (Hall.mem_neighbors r).mpr ⟨avail,x,he,of_decide_eq_true rel⟩

theorem dense_compatibility [DecidableEq α] [DecidableEq β]
    (A : List α) (B : List β) (r : α→β→Prop) [DecidableRel r] (d : Nat)
    (an : A.Nodup) (bn : B.Nodup) (exact : A.length=B.length)
    (margin : B.length=0 ∨ 2*d<B.length)
    (leftMiss : ∀ a∈A, (rowMissing B r a).length≤d)
    (rightMiss : ∀ b∈B, (slotMissing A r b).length≤d) :
    Nonempty (Hall.Selection r A B) := by
  refine Hall.solve r an bn ?_
  intro S sn sub
  by_cases nil : S=[]
  · simp [nil]
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil S nil
    have clause := sn.length_le_of_subset sub
    have sl := List.length_pos_of_mem ha
    have hi : 2*d < B.length := margin.resolve_left (by omega)
    let N := Hall.neighbors r S B
    let E := eligible B r a
    have support : E⊆N := eligible_neighbor B r ha
    have le := List.Nodup.length_le_of_subset (bn.filter _) support
    have loss := leftMiss a (sub ha)
    have whole := row_partition B r a
    change E.length+(rowMissing B r a).length=B.length at whole
    change E.length≤N.length at le
    change S.length≤N.length
    by_cases enough : S.length≤B.length-d
    · omega
    have all : B⊆N := by
      intro y hy
      apply Classical.byContradiction
      intro notNear
      have missing : S⊆slotMissing A r y := by
        intro x hx
        refine List.mem_filter.mpr ⟨sub hx,?_⟩
        have bad : ¬r x y := fun h => notNear ((Hall.mem_neighbors _).mpr ⟨hy,x,hx,h⟩)
        simp [bad]
      have mm := sn.length_le_of_subset missing
      have miss := rightMiss y hy
      omega
    have narrow := bn.length_le_of_subset all
    omega

private theorem attach_nodup (L : List α) (nd : L.Nodup) : L.attach.Nodup := by
  have m : (L.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  exact List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) m

/-- Exact slot matching with reserve difficult rows. The checks use
absolute misses before any deletion, not renewed or independent
randomness after the difficult rows have been assigned. -/
theorem row_from_protected [DecidableEq α] [DecidableEq β]
    (A : List α) (B : List β) (bad : List α) (reserve : List β)
    (r : α→β→Prop) [DecidableRel r] (d : Nat)
    (an : A.Nodup) (bn : B.Nodup) (badn : bad.Nodup) (pn : reserve.Nodup)
    (badSub : bad⊆A) (protectedSub : reserve⊆B) (equ : A.length=B.length)
    (margin : bad.length=A.length ∨ 2*d+bad.length < A.length)
    (badRoom : ∀ a∈bad, bad.length≤(eligible reserve r a).length)
    (goodMiss : ∀ a∈A, a∉bad → (rowMissing B r a).length≤d)
    (slotMiss : ∀ b∈B, (slotMissing A r b).length≤d) :
    Nonempty (Hall.Selection r A B) := by
  have headCuts : Hall.CutCondition r bad reserve := by
    intro S sn sub
    by_cases nil : S=[]
    · simp [nil]
    · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil S nil
      have fill := badRoom a (sub ha)
      have ls := sn.length_le_of_subset sub
      have hold : eligible reserve r a ⊆ Hall.neighbors r S reserve :=
        eligible_neighbor reserve r ha
      have nd : (eligible reserve r a).Nodup := pn.filter _
      have enough := nd.length_le_of_subset hold
      omega
  obtain ⟨P⟩ := Hall.solve r badn pn headCuts
  let K := bad.attach.map P.pick
  have knew : K.Nodup := List.pairwise_map.mpr
    ((attach_nodup _ badn).imp (fun ne eq => ne (P.injective eq)))
  have inK (x : {a // a∈bad}) : P.pick x∈K := List.mem_map.mpr ⟨x,List.mem_attach _ _,rfl⟩
  have inside : K⊆B := by
    intro b h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact protectedSub (P.legal _).1
  let A' := Hall.without A bad
  let B' := Hall.without B K
  have aLen := Hall.length_without an badn badSub
  have bLen := Hall.length_without bn knew inside
  have sameLen : bad.length=K.length := by simp [K]
  have eq' : A'.length=B'.length := by
    change bad.length+A'.length=A.length at aLen
    change K.length+B'.length=B.length at bLen
    omega
  have margin' : B'.length=0 ∨ 2*d<B'.length := by
    change K.length+B'.length=B.length at bLen
    rcases margin with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  have good (a : α) (ha : a∈A') : (rowMissing B' r a).length≤d := by
    have ap := Hall.mem_without.mp ha
    have sub : rowMissing B' r a⊆rowMissing B r a := by
      intro y hy
      obtain ⟨inB',critical⟩ := List.mem_filter.mp hy
      exact List.mem_filter.mpr ⟨(Hall.mem_without.mp inB').1,critical⟩
    have count := List.Nodup.length_le_of_subset ((Hall.without_nodup bn).filter _) sub
    exact Nat.le_trans count (goodMiss a ap.1 ap.2)
  have slots (b : β) (hb : b∈B') : (slotMissing A' r b).length≤d := by
    have sub : slotMissing A' r b⊆slotMissing A r b := by
      intro x hx
      obtain ⟨inA',critical⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨(Hall.mem_without.mp inA').1,critical⟩
    have count := List.Nodup.length_le_of_subset ((Hall.without_nodup an).filter _) sub
    exact Nat.le_trans count (slotMiss b (Hall.mem_without.mp hb).1)
  obtain ⟨rest⟩ := dense_compatibility A' B' r d
    (Hall.without_nodup an) (Hall.without_nodup bn) eq' margin' good slots
  exact ⟨Hall.join inside ⟨P.pick,fun a => ⟨inK a,(P.legal a).2⟩,P.injective⟩ rest⟩

end BHPT.SmallCore.RowHall
