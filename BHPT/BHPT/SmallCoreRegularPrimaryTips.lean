module
public import BHPT.SmallCoreRegularPrimaryResidual
public import BHPT.SmallCoreRegularNear
public import BHPT.SmallCoreRegularConstants

@[expose] public section

/-! Source of the physical primary payment. It assigns original leaves,
not anonymous mass, to every actual fringe payment head. Placing these
leaves in the combined embedding still requires unused host edges and
unused images for the chosen guest. -/
namespace BHPT.SmallCore.Regular
open DiffuseOwner
variable {F : Family g} {n m r p s : Nat} {δ β : Rat} {D : List (Fin g)}

structure PrimaryOwner (F : Family g) (n m : Nat) (x : Fin (m+1)) where
  guest : Fin g
  here : slot F m guest=x
  root : Fin (F guest).order
  pile : n≤10*tipCount (F guest) root

theorem giant_primary_stock (T : Tree) (n spare : Nat) (size : T.size≤n)
    (cap : 10*spare≤n) {u : Fin T.order} (pivot : GiantPivot T n spare u) :
    n≤10*tipCount T u := by
  have pay := giant_leaf_supply T u
  change 2*T.graph.degree u≤T.size+tipCount T u at pay
  unfold GiantPivot at pivot
  omega

theorem marked_primary_owner (input : SortedInput F n m)
    (giants : ∀ i∈D, ∃ u,GiantPivot (F i) n s u) (cap : 10*s≤n)
    {x : Fin (m+1)} (mem : x∈excluded F m D) :
    Nonempty (PrimaryOwner F n m x) := by
  obtain ⟨i,im,here⟩ := (excluded_iff F m D x).mp mem
  obtain ⟨u,hu⟩ := giants i im
  exact ⟨⟨i,here,u,giant_primary_stock (F i) n s (input.bounded i) cap hu⟩⟩

namespace Near
variable {κ : Nat} (N : Near F D n m r κ δ β p)

theorem primary_owner (input : SortedInput F n m)
    (giants : ∀ i∈D, ∃ u,GiantPivot (F i) n s u) (cap : 10*s≤n)
    {x : Fin (m+1)} (mem : x∈excluded F m (flagged F n N.origins D)) :
    Nonempty (PrimaryOwner F n m x) := by
  by_cases giant : x∈excluded F m D
  · exact marked_primary_owner input giants cap giant
  · obtain ⟨e,_,⟨u,hu⟩,pair⟩ := N.paired x mem giant
    have belongs := pair.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    have here := of_decide_eq_true (List.mem_filter.mp belongs).2
    exact ⟨⟨e,here,u,hu⟩⟩

end Near

structure PrimaryTips {x : Fin (m+1)} (A : PrimaryOwner F n m x)
    (heads : List (Fin (m+1+p))) where
  tip : {y // y∈heads}→Fin (F A.guest).order
  pending : ∀ y,tip y∈withheldLeaves (F A.guest).graph A.root
  distinct : ∀ {a b},tip a=tip b→a=b

namespace PrimaryTips
variable {x : Fin (m+1)} {A : PrimaryOwner F n m x}
variable {heads : List (Fin (m+1+p))} (B : PrimaryTips A heads)

theorem tip_leaf (y : {y // y∈heads}) :
    (F A.guest).graph.degree (B.tip y)=1 ∧ (F A.guest).graph.Adj A.root (B.tip y) :=
  withheld_degree _ _ _ (B.pending y)

theorem tip_only_parent (y : {y // y∈heads}) (v : Fin (F A.guest).order)
    (adj : (F A.guest).graph.Adj (B.tip y) v) : v=A.root :=
  withheld_only_parent _ _ _ _ (B.pending y) adj

def originalEdge (y : {y // y∈heads}) : Edge (F A.guest).order :=
  Edge.ofDistinct A.root (B.tip y) ((F A.guest).graph.adj_ne (B.tip_leaf y).2)

theorem original_edge_mem (y : {y // y∈heads}) :
    B.originalEdge y∈(F A.guest).graph.edges :=
  Graph.mem_edge_of_adj _ (B.tip_leaf y).2

theorem original_edge_injective {y z : {y // y∈heads}}
    (e : B.originalEdge y=B.originalEdge z) : y=z := by
  apply B.distinct
  have h := congrArg (other A.root) e
  simpa only [originalEdge,other_ofDistinct] using h

def originalOccurrence (y : {y // y∈heads}) : Leaf.Occurrence F :=
  ⟨A.guest,B.originalEdge y⟩

theorem original_occurrence_mem (y : {y // y∈heads}) :
    B.originalOccurrence y∈Leaf.occurrences F :=
  Leaf.occurs_iff.mpr (B.original_edge_mem y)

end PrimaryTips

/-- Pick an original degree-one leaf for each distinct physical head
using an injection of list-index positions. -/
theorem primary_tips {x : Fin (m+1)} (A : PrimaryOwner F n m x)
    (heads : List (Fin (m+1+p))) (fit : heads.length≤tipCount (F A.guest) A.root) :
    Nonempty (PrimaryTips A heads) := by
  let L := withheldLeaves (F A.guest).graph A.root
  have index (y : {y // y∈heads}) : ∃ i : Fin heads.length, heads.get i=y.val :=
    List.mem_iff_get.mp y.property
  let pick (y : {y // y∈heads}) := Classical.choose (index y)
  let tip (y : {y // y∈heads}) := L.get (Fin.castLE fit (pick y))
  refine ⟨⟨tip,fun y => List.get_mem _ _,?_⟩⟩
  intro a b eq
  have ie :=
    (withheld_distinct (F A.guest).graph A.root).eq_of_getElem_eq
      ((Fin.castLE fit (pick a)).isLt) ((Fin.castLE fit (pick b)).isLt) eq
  have same : pick a=pick b := Fin.ext ie
  apply Subtype.ext
  rw [←Classical.choose_spec (index a),←Classical.choose_spec (index b)]
  exact congrArg heads.get same

namespace Layout
variable {G : Family (m+1)} {qual : Fin (m+1)→Bool} (Z : Layout G F D n r δ β p qual)

theorem payment_length_cap (Q : binQuota n F m D) {x : Fin (m+1)}
    (mem : x∈excluded F m D) {K : List (Fin (m+1+p))}
    (nd : K.Nodup) (sub : K⊆Z.donorLabels) (thin : 30*β≤1) :
    10*(Z.paymentHeads Q x K).length≤n := by
  have count := Z.payment_count Q mem nd sub
  have layout := Z.fringe
  have len : Z.fringeLabels.length=Z.chosen.donors.flatten.length+Z.roster.debris.length+
      ((excluded F m D).length+p) := by
    simp only [fringeLabels,activeFringe,List.length_map,List.length_append,List.length_finRange]
    omega
  rw [←len] at layout
  have fringe := Rat.mul_le_mul_of_nonneg_left layout (by decide +kernel : (0:Rat)≤10)
  have budget := Rat.mul_le_mul_of_nonneg_right thin (Rat.natCast_nonneg (a:=n))
  have fringe10 : 10*Z.fringeLabels.length≤n := by
    apply Rat.natCast_le_natCast.mp
    push_cast
    grind
  omega

theorem pay_from_owner (Q : binQuota n F m D) {x : Fin (m+1)}
    (mem : x∈excluded F m D) {K : List (Fin (m+1+p))}
    (nd : K.Nodup) (sub : K⊆Z.donorLabels) (thin : 30*β≤1)
    (A : PrimaryOwner F n m x) :
    Nonempty (PrimaryTips A (Z.paymentHeads Q x K)) := by
  have d := Z.payment_length_cap Q mem nd sub thin
  exact primary_tips A _ (by have pile := A.pile;omega)

/-- Combining the assignments for any subset of original bins does
not duplicate an original edge occurrence. Different bins necessarily
use different original guest IDs. -/
theorem payment_original_occurrences
    (Q : binQuota n F m D) (K : Fin (m+1)→List (Fin (m+1+p)))
    (A : (x : {x // x∈excluded F m D})→PrimaryOwner F n m x.val)
    (B : (x : {x // x∈excluded F m D})→PrimaryTips (A x) (Z.paymentHeads Q x.val (K x.val))) :
    let Request := (x : {x // x∈excluded F m D}) ×
      {y // y∈Z.paymentHeads Q x.val (K x.val)}
    let use (a : Request) := (B a.1).originalOccurrence a.2
    (∀ a,use a∈Leaf.occurrences F) ∧ (∀ {a b},use a=use b→a=b) := by
  dsimp only
  refine ⟨fun a => (B a.1).original_occurrence_mem a.2,?_⟩
  rintro ⟨x,u⟩ ⟨y,v⟩ same
  have guest : (A x).guest=(A y).guest := congrArg Sigma.fst same
  have bins := congrArg (slot F m) guest
  rw [(A x).here,(A y).here] at bins
  have xy : x=y := Subtype.ext bins
  subst y
  have edge := eq_of_heq (Sigma.mk.inj same).2
  have heads := (B x).original_edge_injective edge
  exact congrArg (Sigma.mk x) heads

end Layout

namespace Paper
theorem primary_paper_rates : 30*farRate≤1 ∧ 30*nearRate≤1 := by decide +kernel
end Paper
end BHPT.SmallCore.Regular
