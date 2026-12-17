module
public import BHPT.SmallCoreHeavyRawRanks
public import BHPT.SmallCoreSeedEdges

@[expose] public section

/-! Concrete heavy seeds at the power-of-two offsets. The entire heavy
pair reserve is available for avoidance accounting; only actual
heavy-heavy original edges enter the used-edge ledger. -/
namespace BHPT.SmallCore.Heavy.Roster
open BlockEligibility
variable {F : Family b} (R : Roster F r) (size : 2^r≤b)

noncomputable def skeleton : State F where
  live := R.selected
  distinct := R.selected_nodup
  placement := R.partialEmbed size
  used := ⟨[],List.nodup_nil⟩

private theorem skeleton_edge_owner (o : Leaf.Occurrence F)
    (known : o∈Leaf.occurrences F) (live : (R.skeleton size).IsInternal o) :
    ∃ p∈R.reserve size o.1,p.val=(R.skeleton size).hostName o := by
  have adj : (F o.1).graph.Adj o.2.low o.2.high :=
    ⟨o.2,Leaf.occurs_iff.mp known,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨e,em,dir⟩ := R.reserve_contains_actual_edge size o.1 live.1 live.2 adj
  have raw : Orientation.name (e.low,e.high)=e.val := by
    have le : e.low.val≤e.high.val := Nat.le_of_lt e.property
    unfold Orientation.name
    rw [ite_eq_left le]
    rfl
  refine ⟨e,em,?_⟩
  change e.val=Orientation.name
    (R.actualImage size o.1 o.2.low,R.actualImage size o.1 o.2.high)
  rcases dir with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q,raw]
  · rw [p,q]
    exact raw.symm.trans (Orientation.name_swap (e.low,e.high)).symm

theorem skeleton_distinct_original : (R.skeleton size).DistinctOriginal := by
  intro o f om fm os fs same
  obtain ⟨e,em,en⟩ := R.skeleton_edge_owner size o om os
  obtain ⟨g,gm,gn⟩ := R.skeleton_edge_owner size f fm fs
  have eq : e=g := Subtype.ext (en.trans (same.trans gn.symm))
  exact (R.skeleton size).constrained_same_guest o f (R.reserve_disjoint size em (eq.symm ▸ gm)) os fs same

noncomputable def initial : State F :=
  (R.skeleton size).installSeedEdges (R.skeleton_distinct_original size)

@[simp] theorem initial_live (i : Fin b) : (R.initial size).live i=R.selected i := rfl

@[simp] theorem initial_image (i : Fin b) (u : Fin (F i).order) :
    ((R.initial size).placement i).image u=R.actualImage size i u := rfl

theorem initial_occupied (i : Fin b) : (R.initial size).occupied i=R.heavyHosts size i := rfl

theorem initial_nonreciprocal : (R.initial size).Nonreciprocal := by
  intro i j ne ij ji
  exact ne (R.no_mutual_heavy size i j ij ji)

theorem initial_distinct_original : (R.initial size).DistinctOriginal :=
  (R.skeleton size).install_seed_distinct (R.skeleton_distinct_original size)

theorem initial_reserved : (R.initial size).Reserved :=
  (R.skeleton size).install_seed_reserved (R.skeleton_distinct_original size)

theorem initial_edges_exact :
    (R.initial size).used.edges.map Subtype.val=(R.initial size).internalNames :=
  (R.skeleton size).install_seed_names (R.skeleton_distinct_original size)

theorem initial_edge_iff (e : Edge b) :
    e∈(R.initial size).used.edges ↔ ∃ o∈Leaf.occurrences F,
      (R.initial size).IsInternal o ∧ (R.initial size).hostName o=e.val :=
  (R.skeleton size).install_seed_mem (R.skeleton_distinct_original size) e

theorem initial_edge_in_reserve (e : Edge b) (em : e∈(R.initial size).used.edges) :
    ∃ i,e∈R.reserve size i := by
  obtain ⟨o,om,inside,name⟩ := (R.initial_edge_iff size e).mp em
  obtain ⟨f,fm,eq⟩ := R.skeleton_edge_owner size o om inside
  have same : f=e := Subtype.ext (eq.trans name)
  exact ⟨o.1,same ▸ fm⟩

end BHPT.SmallCore.Heavy.Roster

namespace BHPT.SmallCore.Heavy.Raw
open BlockEligibility
variable {b : Nat} (F : Family b) (θ : Rat) (n r : Nat)
    (count : ∀ i,(heavyList (F i) θ n).length=r) (size : 2^r≤b)

theorem initial_live_core (i : Fin b) (u : Fin (F i).order)
    (m : u∈((rawRoster F θ n r count).initial size).live i) :
    u∈(F i).coreLabels ∧ θ*(n:Rat)≤(DiffuseOwner.tipCount (F i) u:Rat) := by
  rw [Roster.initial_live,selected_eq F θ n r count i] at m
  exact (heavy_list_mem _ _ _ _).mp m

/-- Exactly one actual occupant for each rank. Ranks give distinct
guests at a given host by uniqueness of offsets within any guest. -/
theorem initial_users_exact (x : Fin b) :
    (((rawRoster F θ n r count).initial size).usersOf x).length=r := by
  let R := rawRoster F θ n r count
  let L := (R.initial size).usersOf x
  let Q := (List.finRange r).map (owner size x)
  have qn : Q.Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp fun {j k} neq eq => neq
      (translate_role_inj size (owner size x j) ((owner_maps size x j).trans
        ((owner_maps size x k).symm.trans (congrArg (fun z => translated size z k) eq).symm)))
  have ln : L.Nodup := (List.nodup_finRange _).filter _
  have eq : L.Perm Q := by
    apply (List.perm_ext_iff_of_nodup ln qn).mpr
    intro i
    rw [(R.initial size).users_iff x i,R.initial_occupied]
    constructor
    · intro m
      obtain ⟨u,um,eq⟩ := List.mem_map.mp m
      obtain ⟨j,_,je⟩ := List.mem_map.mp um
      have ph : R.host size i j=x := by
        rw [←je,R.actualImage_site size] at eq
        exact eq
      exact List.mem_map.mpr ⟨j,List.mem_finRange _,((physical_rank_owner F θ n r count size x i j).mp ph).symm⟩
    · intro m
      obtain ⟨j,_,eq⟩ := List.mem_map.mp m
      have ph := (physical_rank_owner F θ n r count size x i j).mpr eq.symm
      exact List.mem_map.mpr ⟨R.site i j,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,
        (R.actualImage_site size i j).trans ph⟩
  simpa [Q] using eq.length_eq

end BHPT.SmallCore.Heavy.Raw
