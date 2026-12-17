module
public import BHPT.SmallCoreExceptionalTipCharge
public import BHPT.SmallCorePeeledLargestBound

@[expose] public section

namespace BHPT.SmallCore.MultiLeaf
open DiffuseOwner BlockEligibility Assisted

variable {T : Tree} {H J : Graph w}

def Frame.waitAt (A : Frame T H) (x : Fin w) :=
  (A.pending.filter (fun u => decide (A.placed.image (A.parent u)=x))).length

def Frame.frameSite (A : Frame T H) (Q : List (Fin w)) : Prop :=
  ∀ u∈A.live,A.placed.image u∈Q

theorem Frame.pending_parent_core (A : Frame T H) (large : 2≤T.size)
    (covers : T.coreLabels⊆A.live) {u : Fin T.order} (hu : u∈A.pending) :
    A.parent u∈T.coreLabels := by
  have noc : u∉T.coreLabels := fun b => A.separate u (covers b) hu
  obtain ⟨root,hr⟩ := core_root T large
  obtain ⟨x,xm,_,unique⟩ := tree_leaf_toward_live T _ root hr
    (fun u hp => (T.mem_coreLabels u).mpr hp) u noc
  exact (unique _ (A.parentEdge u hu)).symm ▸ xm

private theorem row_mass_ge {α : Type} (A : List α) (w : α→Nat) (x : α) (xm : x∈A) :
    w x≤mass A w := by
  induction A with
  | nil => exact False.elim (List.not_mem_nil xm)
  | cons y L ih =>
    change w x≤w y+mass L w
    rcases List.mem_cons.mp xm with rfl|keep
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih keep) (Nat.le_add_left _ _)

/-- At any physical donor the actual remaining original leaf demand
is bounded by the real original parent charge used by the placement.
There is no extra occupation or disjointness assumption. -/
theorem Frame.waitAt_le_tipCharge (A : Frame T H) {core : List (Fin T.order)}
    (f : PartialEmbedding T.graph J core) (W : List (Fin w))
    (large : 2≤T.size)
    (coverLive : T.coreLabels⊆A.live)
    (same : ∀ u∈T.coreLabels,A.placed.image u=f.image u) {x : Fin w} (xw : x∈W) :
    A.waitAt x≤forestLoad (tipCharge f W) x := by
  let P := A.pending.filter (fun u => decide (A.placed.image (A.parent u)=x))
  by_cases no : P=[]
  · change P.length≤_
    simp [no]
  obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil P no
  let y := A.parent u
  have uPending := (List.mem_filter.mp um).1
  have yCore := A.pending_parent_core large coverLive uPending
  have yHost : A.placed.image y=x := of_decide_eq_true (List.mem_filter.mp um).2
  have actual := (same _ yCore).symm.trans yHost
  have all : P⊆withheldLeaves T.graph y := by
    intro z zm
    obtain ⟨zm,near⟩ := List.mem_filter.mp zm
    have pz := A.parentLive z zm
    have pu := A.parentLive u uPending
    have src := A.placed.injectiveOn pz pu ((of_decide_eq_true near).trans yHost.symm)
    have off : z∉T.coreLabels := fun p => A.separate z (coverLive p) zm
    have degree := T.graph.degree_pos_of_adj (A.parentEdge _ zm)
    rw [Tree.mem_coreLabels] at off
    change z ∈ withheldLeaves T.graph y
    change A.parent z=y at src
    exact tip_membership.mpr ⟨by omega,by rw [←src]; exact T.graph.adj_symm (A.parentEdge z zm)⟩
  have pd : P.Nodup := A.pendingND.filter _
  have bound : P.length≤tipCount T y := pd.length_le_of_subset all
  let row := (f.image y,tipCount T y)
  have mem : row∈tipCharge f W := List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨yCore,decide_eq_true (actual.symm ▸ xw)⟩,rfl⟩
  have high := row_mass_ge (tipCharge f W) (fun a => if a.1=x then a.2 else 0) row mem
  change (if f.image y=x then tipCount T y else 0)≤_ at high
  have ay : f.image y=x := actual
  exact Nat.le_trans bound (by simpa only [ay,ite_true,forestLoad] using high)

end BHPT.SmallCore.MultiLeaf
