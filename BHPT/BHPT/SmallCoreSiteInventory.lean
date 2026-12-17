module
public import BHPT.SmallCoreOwnerTickets
public import BHPT.SmallCoreForestOrder

@[expose] public section

/-! Rooted tasks are the actual still-unplaced vertices of the
induced core. Future-child weight charges any original child at most
once, even when the fixed sites break the remaining forest. -/
namespace BHPT.SmallCore.SiteInventory
open SafePairs DiffuseOwner

def remaining (T : Tree) (fixed : List (Fin T.order)) : List (Fin T.order) :=
  T.coreLabels.filter (fun x => decide (x∉fixed))

theorem remaining_iff (T : Tree) (fixed : List (Fin T.order)) (x : Fin T.order) :
    x∈remaining T fixed ↔ x∈T.coreLabels ∧ x∉fixed := by simp [remaining]

noncomputable def order (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order)) :
    List (Fin T.order) := orderedForest T root (remaining T fixed)

theorem order_iff (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order)) (x : Fin T.order) :
    x∈order T root fixed↔x∈T.coreLabels ∧ x∉fixed :=
  ((orderedForest_perm T root _).mem_iff).trans (remaining_iff T fixed x)
 
theorem order_distinct (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order)) :
    (order T root fixed).Nodup :=
  (orderedForest_perm T root _).symm.nodup (((List.nodup_finRange _).filter _).filter _)

theorem order_parent_first (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order)) :
    (order T root fixed).Pairwise (fun x y => T.graph.depth root x≤T.graph.depth root y) :=
  orderedForest_ordered T root _

noncomputable def children (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (x : Fin T.order) : List (Fin T.order) := by
  classical
  exact (remaining T fixed).filter (fun y =>
    decide (T.graph.Adj x y ∧ T.graph.depth root x<T.graph.depth root y))

theorem children_iff (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (x y : Fin T.order) :
    y∈children T root fixed x↔
      (y∈T.coreLabels ∧ y∉fixed) ∧ T.graph.Adj x y ∧ T.graph.depth root x<T.graph.depth root y := by
  classical
  simp [children,remaining_iff]

theorem children_nd (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (x : Fin T.order) : (children T root fixed x).Nodup :=
  (((List.nodup_finRange _).filter _).filter _).filter _

theorem child_unique (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    {x y z : Fin T.order} (a : z∈children T root fixed x) (c : z∈children T root fixed y) :
    x=y := by
  rw [children_iff] at a c
  exact earlier_neighbor_unique T root (T.graph.adj_symm a.2.1) (T.graph.adj_symm c.2.1)
    (Nat.le_of_lt a.2.2) (Nat.le_of_lt c.2.2)

/-- Every placed neighbor of a nonseed vertex is either a seed or the
one earlier nonseed neighbor. The remaining-neighbor list really is
charged to a rooted child of that very vertex. -/
theorem earlier_neighbor (T : Tree) (root : Fin T.order) (fixed P Q : List (Fin T.order))
    (x : Fin T.order) (split : order T root fixed=P++x::Q) :
    (∀ z∈Q,T.graph.Adj x z→z∈children T root fixed x) ∧
    (∀ y∈P,∀ z∈P,T.graph.Adj x y→T.graph.Adj x z→y=z) := by
  have sorted := order_parent_first T root fixed
  rw [split,List.pairwise_append,List.pairwise_cons] at sorted
  constructor
  · intro z zm edge
    have zFull : z∈order T root fixed := by
      rw [split]
      exact List.mem_append_right P (List.mem_cons_of_mem _ zm)
    have cmp := sorted.2.1.1 z zm
    have options := adjacent_depth_direction T root edge
    exact (children_iff T root fixed _ _).mpr
      ⟨(order_iff T root fixed z).mp zFull,edge,options.resolve_right (by omega)⟩
  · intro y ym z zm e f
    exact earlier_neighbor_unique T root e f
      (sorted.2.2 y ym x List.mem_cons_self) (sorted.2.2 z zm x List.mem_cons_self)

private theorem nonneg_mass (A : List α) (w : α→Rat) (h : ∀ x∈A,0≤w x) :
    0≤rowMass A w := by
  have p := rowMass_le A (fun _ => 0) w h
  rwa [rowMass_const,Rat.zero_mul] at p

theorem mass_subset [DecidableEq α] {A B : List α} (an : A.Nodup) (bn : B.Nodup) (sub : A⊆B)
    (w : α→Rat) (h : ∀ x∈B,0≤w x) :
    rowMass A w≤rowMass B w := by
  let K := B.filter (fun x => decide (x∈A))
  let R := B.filter (fun x => !decide (x∈A))
  have eq : A.Perm K := (List.perm_ext_iff_of_nodup an (bn.filter _)).mpr (by
    intro x
    change _↔x∈B.filter _
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun e => ⟨sub e,e⟩,And.right⟩)
  have cut := rowMass_partition B (fun x => decide (x∈A)) w
  change rowMass B w=rowMass K w+rowMass R w at cut
  have p := nonneg_mass R w (fun x hx => h x (List.mem_filter.mp hx).1)
  rw [rowMass_perm eq,cut]
  grind

noncomputable def futureWeight (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (u : Fin T.order) : Rat :=
  rowMass (children T root fixed u) (fun x => (tipCount T x:Rat))

theorem future_weight_total (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (L : List (Fin T.order)) (nd : L.Nodup) :
    rowMass L (futureWeight T root fixed)≤(mass T.coreLabels (tipCount T):Rat) := by
  let C := children T root fixed
  have dn : (L.flatMap C).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun u _ => children_nd T root fixed u,?_⟩
    exact nd.imp (fun {u v} ne x hm y hn eq =>
      ne (child_unique T root fixed hm (eq.symm ▸ hn)))
  have sub : L.flatMap C⊆T.coreLabels := by
    intro x h
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp h
    exact ((children_iff T root fixed u x).mp hu).1.1
  unfold futureWeight
  rw [←SampleFactorial.rowMass_flatMap]
  have copy := mass_subset dn ((List.nodup_finRange _).filter _) sub
    (fun x => (tipCount T x:Rat)) (fun _ _ => Rat.natCast_nonneg)
  calc
    _≤rowMass T.coreLabels (fun x => (tipCount T x:Rat)) := copy
    _=_ := BlockEligibility.Weighted.Hybrid.TinyTape.rowMass_nat T.coreLabels (tipCount T)

noncomputable def good (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (degreeScale C : Rat) (u : Fin T.order) : Bool :=
  decide (degreeScale*(T.coreGraph.degree u:Rat)≤C*(tipCount T u:Rat) ∧
    futureWeight T root fixed u≤C*(tipCount T u:Rat))

noncomputable def bad (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (degreeScale C : Rat) : List (Fin T.order) :=
  (order T root fixed).filter (fun x => !good T root fixed degreeScale C x)

/-- The bad weight bound depends only on the true list of future
children and on the original core degree sum. -/
theorem bad_weight_charge (T : Tree) (root : Fin T.order) (fixed : List (Fin T.order))
    (degreeScale C : Rat) (scale0 : 0≤degreeScale) :
    C*rowMass (bad T root fixed degreeScale C) (fun x => (tipCount T x:Rat))≤
      degreeScale*(2*(T.coreGraph.edges.length:Rat))+(mass T.coreLabels (tipCount T):Rat) := by
  let X := bad T root fixed degreeScale C
  let w (x : Fin T.order) : Rat := (tipCount T x:Rat)
  let d (x : Fin T.order) : Rat := (T.coreGraph.degree x:Rat)
  let p := futureWeight T root fixed
  have here (x : Fin T.order) (hx : x∈X) : C*w x≤degreeScale*d x+p x := by
    have e := (List.mem_filter.mp hx).2
    change (!good T root fixed degreeScale C x)=true at e
    unfold good at e
    have a : 0≤degreeScale*d x := Rat.mul_nonneg scale0 Rat.natCast_nonneg
    have b : 0≤p x := nonneg_mass _ _ (fun _ _ => Rat.natCast_nonneg)
    by_cases h : degreeScale*d x≤C*w x
    · have notSecond : ¬p x≤C*w x := by
        intro se
        simp [d,p,w,h,se] at e
      have q := Rat.le_of_lt (Rat.not_le.mp notSecond)
      grind
    · have q := Rat.le_of_lt (Rat.not_le.mp h)
      grind
  have bound := rowMass_le X (fun x => C*w x) (fun x => degreeScale*d x+p x) here
  rw [rowMass_add,rowMass_scale,rowMass_scale] at bound
  have nx : X.Nodup := (order_distinct T root fixed).filter _
  have sub : X⊆T.coreLabels :=
    fun x hx => ((order_iff T root fixed x).mp (List.mem_filter.mp hx).1).1
  have deg := mass_subset nx ((List.nodup_finRange _).filter _) sub d (fun _ _ => Rat.natCast_nonneg)
  have sum := T.coreGraph.degree_sum T.coreLabels ((List.nodup_finRange _).filter _)
    (fun e em => ((T.graph.mem_induce T.coreLabels e).mp em).2)
  change mass T.coreLabels T.coreGraph.degree=2*T.coreGraph.edges.length at sum
  have dBound : rowMass X d≤2*(T.coreGraph.edges.length:Rat) := by
    calc
      _≤rowMass T.coreLabels (fun x => (T.coreGraph.degree x:Rat)) := deg
      _=(mass T.coreLabels T.coreGraph.degree:Rat) :=
        BlockEligibility.Weighted.Hybrid.TinyTape.rowMass_nat T.coreLabels T.coreGraph.degree
      _=_ := by rw [sum,Rat.natCast_mul]; rfl
  have dc := Rat.mul_le_mul_of_nonneg_left dBound scale0
  have pc := future_weight_total T root fixed X nx
  change _≤degreeScale*(2*(T.coreGraph.edges.length:Rat))+(mass T.coreLabels (tipCount T):Rat)
  grind

end BHPT.SmallCore.SiteInventory
