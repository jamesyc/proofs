module
public import BHPT.AtomDecompNormalize
public import BHPT.AtomDecompTrim
public import BHPT.AtomDecompCollar

@[expose] public section

namespace BHPT.AtomPrep.Decomp
open PathCase

variable {g n K c w l N : Nat} {F : Family g}

def richRows (N c : Nat) (s : Fin g → Nat) :=
  (List.finRange g).filter (fun i => decide (N≤1944*c*s i))

theorem bare_bound {T : Tree} (P : BarePacking T) : P.count≤T.order := by
  let f := fun i => (P.paths i).label 0
  have d : ((List.finRange P.count).map f).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange _).imp (fun ne => P.vertexDisjoint ne 0 0))
  have s : (List.finRange P.count).map f ⊆ List.finRange T.order :=
    fun {x} _ => List.mem_finRange x
  simpa only [List.length_map,List.length_finRange] using d.length_le_of_subset s

theorem leaf_bound (T : Tree) : T.leafParents≤T.order :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

theorem rich_bare (h : NormalStock n F) (P : (i : Fin g)→BarePacking (F i))
    (stock : hostBudget n≤162*c*bareStock F P) :
    hostOrder n≤972*c*(richRows (hostOrder n) c (fun i => (P i).count)).length :=
  h.rich c _ (fun i => Nat.le_trans (bare_bound _) (h.within i)) stock

theorem rich_leaves (h : NormalStock n F)
    (stock : hostBudget n≤162*c*leafStock F) :
    hostOrder n≤972*c*(richRows (hostOrder n) c (fun i => (F i).leafParents)).length :=
  h.rich c _ (fun i => Nat.le_trans (leaf_bound _) (h.within i)) stock

theorem rich_remainder (big : 1944*c≤w) (pos : 0<c) {f q loss : Nat}
    (abundant : N≤1944*c*f) (budget : 4*w*loss≤N) (small : 3888*c*q≤N) :
    q+loss≤f := by
  have a : 3888*c*loss≤N := Nat.le_trans (Nat.mul_le_mul_right _ (show 3888*c≤4*w by omega)) budget
  have e : 3888*c*f=2*(1944*c*f) := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ (show 0<3888*c by omega)
  rw [Nat.mul_add,e]
  omega

namespace Stage
variable (S : Stage F K w l N)

/-- Rich rows survive both kinds of deterministic exclusions.
The caller chooses the exact shape of every crop independently. -/
theorem path_room (big : 1944*c≤w) (pos : 0<c)
    (P : (i : Fin g)→BarePacking (F i)) {i} (row : i∈richRows N c (fun j => (P j).count))
    {q} (small : 3888*c*q≤N) :
    q+(S.plans i).topology.skeleton.length+(S.plans i).topology.newOrder.length≤(P i).count := by
  have a : N≤1944*c*(P i).count := of_decide_eq_true (List.mem_filter.mp row).2
  have e := rich_remainder big pos a (S.priced i).excludedTips small
  omega

theorem leaf_room (big : 1944*c≤w) (pos : 0<c)
    {i} (row : i∈richRows N c (fun j => (F j).leafParents)) {q} (small : 3888*c*q≤N) :
    q≤S.capacity i := by
  have a : N≤1944*c*(F i).leafParents := of_decide_eq_true (List.mem_filter.mp row).2
  have e := rich_remainder big pos a (S.priced i).excludedTips small
  have enough := (S.plans i).available
  unfold capacity
  omega

noncomputable def uncut : AtomDecomposition F K := fun i => (S.plans i).topology

theorem uncut_sound : S.uncut.Sound := fun i => (S.plans i).sound

theorem uncut_cap : S.uncut.NonhubCap (topCut w K N) :=
  S.uncut.cap_of_cuts S.plans _ (fun i => (S.priced i).upper) (fun _ => rfl)

theorem select_paths (big : 1944*c≤w) (pos : 0<c) (P : (i : Fin g)→BarePacking (F i))
    (q : Fin g→Nat) (kind : (i : Fin g)→Fin (q i)→CropKind)
    (active : ∀ i,0<q i→i∈richRows N c (fun j => (P j).count))
    (small : ∀ i,3888*c*q i≤N) :
    ∃ C : Plans P,(∀ i,(S.plans i).Clear (C i)) ∧
      ∀ i, ∃ e : (C i).count=q i, ∀ a,(C i).kind a=kind i (Fin.cast e a) := by
  have u (i) : q i≤(usableIds (P i) (S.plans i).barriers).length := by
    by_cases m : 0<q i
    · have enough := S.path_room big pos P (active i m) (small i)
      have actual := (S.plans i).available_runs (P i)
      omega
    · omega
  exact ⟨fun i => usablePlan (P i) (S.plans i).barriers (q i) (kind i) (u i),
    fun i => usablePlan_buffer _ _ _ _ _,fun _ => ⟨rfl,fun _ => rfl⟩⟩

variable {P : (i : Fin g) → BarePacking (F i)} (C : Plans P)

noncomputable def trim (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Clear (C i)) :
    S.uncut.Trim where
  cuts i := (S.plans i).cut (C i) (Nat.le_trans high (S.priced i).lower) (ok i)

theorem endpoints (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Clear (C i))
    (i) (a : Fin (C i).count) :
    ∃ A B, ((S.trim C high ok).cuts i).EndSite (((C i).request a).site 0) A ∧
      ((S.trim C high ok).cuts i).EndSite
        (((C i).request a).site (Fin.last ((C i).kind a).length)) B ∧ A≠B :=
  (S.plans i).separated_endpoints (C i) (Nat.le_trans high (S.priced i).lower) (ok i) a

end Stage
end BHPT.AtomPrep.Decomp
