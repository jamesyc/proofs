module
public import BHPT.SmallCoreFlowTickets
public import BHPT.SmallCoreCutCount
public import BHPT.SmallCoreSafeCycle
public import BHPT.SmallCoreAnchorMass

@[expose] public section

/-! Exact degree-to-cut conversion for the real noncycle block graph. -/
namespace BHPT.SmallCore.ComplementaryFlow
variable {v : Nat}

def cross (H : Graph v) (X : List (Fin v)) : List (Edge v) :=
  H.edges.filter fun e => decide ((e.low∈X ∧ e.high∉X) ∨ (e.high∈X ∧ e.low∉X))

theorem cross_complement (H : Graph v) (X : List (Fin v)) :
    cross H (complement X)=cross H X := by
  unfold cross
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,mem_complement]
  grind

private theorem selected_ends (X : List (Fin v)) (nd : X.Nodup) (e : Edge v) :
    (X.filter (fun x => Graph.incident x e)).length =
      (if e.low∈X then 1 else 0)+(if e.high∈X then 1 else 0) := by
  let S := [e.low,e.high].filter (fun x => decide (x∈X))
  have one : ([e.low,e.high] : List (Fin v)).Nodup := by simp [e.low_ne_high]
  have eq : (X.filter (fun x => Graph.incident x e)).Perm S :=
    (List.perm_ext_iff_of_nodup (nd.filter _) (one.filter _)).mpr (by
      intro x
      simp [Graph.incident]
      grind)
  rw [eq.length_eq]
  by_cases lo : e.low∈X <;> by_cases hi : e.high∈X <;> simp [S,lo,hi]

theorem degree_cut (H : Graph v) (X : List (Fin v)) (nd : X.Nodup) :
    mass X H.degree=2*(H.induce X).edges.length+(cross H X).length := by
  have turn := mass_filter_count X H.edges Graph.incident
  change mass X H.degree=mass H.edges (fun e => (X.filter (fun x => Graph.incident x e)).length) at turn
  rw [turn]
  have fn : (fun e : Edge v => (X.filter (fun x => Graph.incident x e)).length) =
      (fun e => (if e.low∈X ∧ e.high∈X then 2 else 0)+
        (if (e.low∈X ∧ e.high∉X) ∨ (e.high∈X ∧ e.low∉X) then 1 else 0)) := by
    funext e
    rw [selected_ends X nd]
    by_cases lo : e.low∈X <;> by_cases hi : e.high∈X <;> simp [lo,hi]
  rw [fn,mass_add]
  have inner := DegreeLedger.sum_filter_as_weight H.edges
    (fun e => decide (e.low∈X ∧ e.high∈X)) (fun _ => 2)
  have outer := DegreeLedger.sum_filter_as_weight H.edges
    (fun e => decide ((e.low∈X ∧ e.high∉X) ∨ (e.high∈X ∧ e.low∉X))) (fun _ => 1)
  simp only [decide_eq_true_eq] at inner outer
  change mass (H.induce X).edges (fun _ => 2)=
    mass H.edges (fun e => if e.low∈X ∧ e.high∈X then 2 else 0) at inner
  change mass (cross H X) (fun _ => 1)=mass H.edges (fun e =>
    if (e.low∈X ∧ e.high∉X) ∨ (e.high∈X ∧ e.low∉X) then 1 else 0) at outer
  rw [←inner,←outer,mass_const,mass_const,Nat.one_mul]

theorem degree_total (H : Graph v) :
    mass (List.finRange v) H.degree=2*H.edges.length := by
  rw [degree_cut H _ (List.nodup_finRange _)]
  have inside : (H.induce (List.finRange v)).edges=H.edges := by
    unfold Graph.induce
    exact List.filter_eq_self.mpr (fun _ _ => decide_eq_true ⟨List.mem_finRange _,List.mem_finRange _⟩)
  have outside : cross H (List.finRange v)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e em
    exact (of_decide_eq_true (List.mem_filter.mp em).2).elim
      (fun h => h.2 (List.mem_finRange _)) (fun h => h.2 (List.mem_finRange _))
  rw [inside,outside,List.length_nil,Nat.add_zero]

theorem cross_lower (H : Graph v) (Hlarge : 4≤v)
    (degree : ∀ x,v≤H.degree x+3) (X : List (Fin v)) (nd : X.Nodup)
    (small : X.length≤v/2) :
    X.length*(v/2-2)≤(cross H X).length := by
  let n := X.length
  have nl : n≤v/2 := small
  have half : v/2≤v-n := by omega
  have degSum := DegreeLedger.sum_map_le X (fun _ => v-3) H.degree (fun x _ => by
    have h := degree x
    omega)
  change mass X (fun _ => v-3)≤mass X H.degree at degSum
  rw [mass_const,degree_cut H X nd] at degSum
  have inner := edges_of_labels_le X (H.induce X).edges nd (H.induce X).nodup
    (fun e em => ((H.mem_induce _ e).mp em).2)
  have t := Nat.mul_le_mul_left 2 inner
  rw [Edge.twice_capacity] at t
  change 2*(H.induce X).edges.length≤n*(n-1) at t
  have t' : n*(n-1)+n*(v/2-2)≤(v-3)*n := by
    rw [←Nat.mul_add,Nat.mul_comm (v-3)]
    apply Nat.mul_le_mul_left
    by_cases zero : n=0
    · omega
    · omega
  change (v-3)*n≤2*(H.induce X).edges.length+(cross H X).length at degSum
  change n*(v/2-2)≤(cross H X).length
  omega

theorem cross_min (H : Graph v) (Hlarge : 4≤v)
    (degree : ∀ x,v≤H.degree x+3) (X : List (Fin v)) (nd : X.Nodup) :
    min X.length (complement X).length*(v/2-2)≤(cross H X).length := by
  have size := complement_length X nd
  by_cases sm : X.length≤(complement X).length
  · rw [Nat.min_eq_left sm]
    exact cross_lower H Hlarge degree X nd (by omega)
  · rw [Nat.min_eq_right (Nat.le_of_not_ge sm),←cross_complement H X]
    exact cross_lower H Hlarge degree _ (complement_nodup X) (by omega)

end BHPT.SmallCore.ComplementaryFlow
