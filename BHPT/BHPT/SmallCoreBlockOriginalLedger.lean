module
public import BHPT.SmallCoreBlockProtection
public import BHPT.LeafPacking

@[expose] public section

/-! Exact original-edge ownership through each native block insertion,
and the final retained-core list expected by MultiLeaf.finish. -/
namespace BHPT.SmallCore.BlockEligibility.State
open SafePairs
variable {F : Family b} (S : State F)

def IsInternal (o : Leaf.Occurrence F) : Prop :=
  o.2.low∈S.live o.1 ∧ o.2.high∈S.live o.1

instance (o : Leaf.Occurrence F) : Decidable (S.IsInternal o) :=
  inferInstanceAs (Decidable (o.2.low∈S.live o.1 ∧ o.2.high∈S.live o.1))

def hostName (o : Leaf.Occurrence F) : Orientation.Arc b :=
  Orientation.name ((S.placement o.1).image o.2.low,(S.placement o.1).image o.2.high)

def DistinctOriginal : Prop :=
  ∀ o f : Leaf.Occurrence F,o∈Leaf.occurrences F→f∈Leaf.occurrences F→
    S.IsInternal o→S.IsInternal f→S.hostName o=S.hostName f→o=f

def internalNames : List (Orientation.Arc b) :=
  ((Leaf.occurrences F).filter fun o => decide (S.IsInternal o)).map S.hostName

private theorem mapped_of_partial {L : List α} (nd : L.Nodup) (f : α→β)
    (inj : ∀ x∈L,∀ y∈L,f x=f y→x=y) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have h := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih h.2 (fun x xm y ym eq =>
      inj x (List.mem_cons_of_mem _ xm) y (List.mem_cons_of_mem _ ym) eq)⟩
    intro used
    obtain ⟨x,xm,eq⟩ := List.mem_map.mp used
    exact h.1 ((inj x (List.mem_cons_of_mem _ xm) a List.mem_cons_self eq) ▸ xm)

theorem internal_names_nodup (h : S.DistinctOriginal) : S.internalNames.Nodup := by
  unfold internalNames
  apply mapped_of_partial ((Leaf.occurrences_unique F).filter _) S.hostName
  intro o om f fm eq
  have left := List.mem_filter.mp om
  have right := List.mem_filter.mp fm
  exact h o f left.1 right.1 (of_decide_eq_true left.2) (of_decide_eq_true right.2) eq

theorem internal_iff_mem {o : Leaf.Occurrence F} (live : S.IsInternal o)
    (occ : o∈Leaf.occurrences F) : S.hostName o∈S.internalNames :=
  List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨occ,decide_eq_true live⟩,rfl⟩

theorem name_from_graph_adjacency {G : Graph w} {x y : Fin w} (ad : G.Adj x y) :
    ∃ e∈G.edges,e.val=Orientation.name (x,y) := by
  obtain ⟨e,used,xy⟩ := ad
  have straight : Orientation.name (e.low,e.high)=e.val := by
    have h : e.low.val≤e.high.val := Nat.le_of_lt e.property
    unfold Orientation.name
    rw [ite_eq_left h]
    rfl
  refine ⟨e,used,?_⟩
  rcases xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact straight.symm
  · rw [←Orientation.name_swap (e.low,e.high)] at straight
    exact straight.symm

theorem old_is_paid (R : S.Reserved) (o : Leaf.Occurrence F) (occ : o∈Leaf.occurrences F)
    (live : S.IsInternal o) : ∃ e∈S.used.edges,e.val=S.hostName o := by
  have orig : (F o.1).graph.Adj o.2.low o.2.high :=
    ⟨o.2,Leaf.occurs_iff.mp occ,.inl ⟨rfl,rfl⟩⟩
  exact name_from_graph_adjacency (R o.1 _ _ live.1 live.2 orig)

theorem constrained_same_guest (o f : Leaf.Occurrence F)
    (guest : o.1=f.1) (ol : S.IsInternal o) (fl : S.IsInternal f)
    (same : S.hostName o=S.hostName f) : o=f := by
  obtain ⟨i,o⟩ := o
  obtain ⟨j,f⟩ := f
  change i=j at guest
  subst j
  have m := Leaf.sorted_name_inj same
  rcases m with ⟨a,c⟩ | ⟨a,c⟩
  · have low := (S.placement i).injectiveOn ol.1 fl.1 a
    have high := (S.placement i).injectiveOn ol.2 fl.2 c
    exact congrArg (fun e => (⟨i,e⟩ : Leaf.Occurrence F)) (Subtype.ext (Prod.ext low high))
  · have low : o.low=f.high := (S.placement i).injectiveOn ol.1 fl.2 a
    have high : o.high=f.low := (S.placement i).injectiveOn ol.2 fl.1 c
    have h : o.low.val<o.high.val := o.property
    have k : f.low.val<f.high.val := f.property
    rw [low,high] at h
    omega

namespace StepRecord
variable {S} {i : Fin b} {u : Fin (F i).order} {a : Fin b} (R : S.StepRecord i u a)

theorem old_names_same (o : Leaf.Occurrence F) (old : S.IsInternal o) :
    R.next.hostName o=S.hostName o := by
  unfold hostName
  rw [R.oldImages o.1 _ old.1,R.oldImages o.1 _ old.2]

theorem new_guest (o : Leaf.Occurrence F) (old : ¬S.IsInternal o) (now : R.next.IsInternal o) :
    o.1=i := by
  by_cases h : o.1=i
  · exact h
  · exact False.elim (old ⟨R.liveAway o.1 h ▸ now.1,R.liveAway o.1 h ▸ now.2⟩)

private theorem newly_paid (o : Leaf.Occurrence F) (occ : o∈Leaf.occurrences F)
    (old : ¬S.IsInternal o) (now : R.next.IsInternal o) :
    ∃ e∈newEdges a (S.predecessorNames i u),e.val=R.next.hostName o := by
  have guest := R.new_guest o old now
  obtain ⟨j,f⟩ := o
  change j=i at guest
  subst j
  have orig : (F i).graph.Adj f.low f.high :=
    ⟨f,Leaf.occurs_iff.mp occ,.inl ⟨rfl,rfl⟩⟩
  have al (v : Fin (F i).order) (inside : v∈R.next.live i) : v=u ∨ v∈S.live i :=
    List.mem_cons.mp (R.liveHere ▸ inside)
  have shared (y : Fin (F i).order) (oldY : y∈S.live i) (edge : (F i).graph.Adj u y) :
      ∃ e∈newEdges a (S.predecessorNames i u),e.val=Orientation.name (a,(S.placement i).image y) := by
    let tail := (S.placement i).image y
    have eqa : a≠tail := fun same => (F i).graph.adj_ne edge
      ((R.next.placement i).injectiveOn (R.liveHere ▸ List.mem_cons_self)
        (R.liveHere ▸ List.mem_cons_of_mem _ oldY)
        (by rw [R.newImage,R.oldImages i _ oldY]; exact same))
    have parent := (S.predecessor_names_iff i u tail).mpr ⟨y,oldY,edge,rfl⟩
    exact ⟨Edge.ofDistinct a tail eqa,new_edge_pays a tail eqa _ parent,Leaf.name_ofDistinct eqa⟩
  rcases al f.low now.1 with x | x <;> rcases al f.high now.2 with y | y
  · exact False.elim (f.low_ne_high (x.trans y.symm))
  · obtain ⟨e,em,eq⟩ := shared f.high y (x ▸ orig)
    refine ⟨e,em,?_⟩
    change e.val=Orientation.name ((R.next.placement i).image f.low,(R.next.placement i).image f.high)
    rw [x,R.newImage,R.oldImages i f.high y]
    exact eq
  · obtain ⟨e,em,eq⟩ := shared f.low x (y ▸ (F i).graph.adj_symm orig)
    refine ⟨e,em,?_⟩
    change e.val=Orientation.name ((R.next.placement i).image f.low,(R.next.placement i).image f.high)
    rw [y,R.newImage,R.oldImages i f.low x]
    exact eq.trans (Orientation.name_swap (a,(S.placement i).image f.low)).symm
  · exact False.elim (old ⟨x,y⟩)

theorem originals_stay_distinct (reserved : S.Reserved) (distinct : S.DistinctOriginal) :
    R.next.DistinctOriginal := by
  intro o f oo fo oi fi eq
  have unique : (S.used.edges++newEdges a (S.predecessorNames i u)).Nodup :=
    R.usedExact ▸ R.next.used.nodup
  have sep := (List.nodup_append.mp unique).2.2
  have incompatible (x y : Leaf.Occurrence F) (xo : x∈Leaf.occurrences F) (yo : y∈Leaf.occurrences F)
      (had : S.IsInternal x) (none : ¬S.IsInternal y) (inside : R.next.IsInternal y)
      (eq : R.next.hostName x=R.next.hostName y) : False := by
    obtain ⟨e,em,en⟩ := S.old_is_paid reserved x xo had
    obtain ⟨g,gm,gn⟩ := R.newly_paid y yo none inside
    have m := (R.old_names_same x had).symm.trans eq
    exact sep e em g gm (Subtype.ext (en.trans (m.trans gn.symm)))
  by_cases old : S.IsInternal o <;> by_cases before : S.IsInternal f
  · exact distinct o f oo fo old before ((R.old_names_same o old).symm.trans
      (eq.trans (R.old_names_same f before)))
  · exact False.elim (incompatible o f oo fo old before fi eq)
  · exact False.elim (incompatible f o fo oo before old oi eq.symm)
  · exact R.next.constrained_same_guest o f
      ((R.new_guest o old oi).trans (R.new_guest f before fi).symm) oi fi eq

end StepRecord
end BHPT.SmallCore.BlockEligibility.State
