module
public import BHPT.SmallCoreBlockOriginalLedger

@[expose] public section

/-! Attach the real edge ledger to a pre-seeded block placement.
No candidate-only pair is inserted into the physical used graph. -/
namespace BHPT.SmallCore.BlockEligibility.State
variable {F : Family b} (S : State F)

def seedOccurrences : List (Leaf.Occurrence F) :=
  (Leaf.occurrences F).filter (fun o => decide (S.IsInternal o))

theorem mem_seed_occurrences {o : Leaf.Occurrence F} :
    o∈S.seedOccurrences ↔ o∈Leaf.occurrences F ∧ S.IsInternal o := by
  simp [seedOccurrences]

def seedEdge (a : {o // o∈S.seedOccurrences}) : Edge b :=
  Edge.ofDistinct ((S.placement a.val.1).image a.val.2.low)
    ((S.placement a.val.1).image a.val.2.high) (fun eq =>
      have live := (S.mem_seed_occurrences.mp a.property).2
      a.val.2.low_ne_high ((S.placement a.val.1).injectiveOn live.1 live.2 eq))

theorem seed_edge_name (a : {o // o∈S.seedOccurrences}) :
    (S.seedEdge a).val=S.hostName a.val :=
  Leaf.name_ofDistinct _

theorem seed_edge_distinct (separate : S.DistinctOriginal)
    {a c : {o // o∈S.seedOccurrences}} (eq : S.seedEdge a=S.seedEdge c) : a=c := by
  obtain ⟨ao,ai⟩ := S.mem_seed_occurrences.mp a.property
  obtain ⟨co,ci⟩ := S.mem_seed_occurrences.mp c.property
  apply Subtype.ext
  apply separate a.val c.val ao co ai ci
  simpa only [S.seed_edge_name] using congrArg Subtype.val eq

def seedEdges : List (Edge b) := S.seedOccurrences.attach.map S.seedEdge

theorem seed_edges_nodup (separate : S.DistinctOriginal) : S.seedEdges.Nodup := by
  have nd : S.seedOccurrences.Nodup := (Leaf.occurrences_unique F).filter _
  have att : S.seedOccurrences.attach.Nodup := by
    have keep : (S.seedOccurrences.attach.map Subtype.val).Nodup := by
      rwa [List.attach_map_subtype_val]
    exact List.Pairwise.of_map Subtype.val (fun _ _ ne h => ne (congrArg Subtype.val h)) keep
  exact List.Pairwise.map _ (fun _ _ ne same => ne (S.seed_edge_distinct separate same)) att

/-- Replace the placeholder (or former) used graph with the exact
edge images on the already placed original vertices. -/
def installSeedEdges (separate : S.DistinctOriginal) : State F :=
  { S with used := ⟨S.seedEdges,S.seed_edges_nodup separate⟩ }

theorem install_seed_names (separate : S.DistinctOriginal) :
    (S.installSeedEdges separate).used.edges.map Subtype.val=S.internalNames := by
  change (S.seedOccurrences.attach.map S.seedEdge).map Subtype.val=
    S.seedOccurrences.map S.hostName
  calc
    _ = (S.seedOccurrences.attach.map Subtype.val).map S.hostName := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left (fun a _ => S.seed_edge_name a)
    _ = _ := by rw [List.attach_map_subtype_val]

theorem install_seed_mem (separate : S.DistinctOriginal) (e : Edge b) :
    e∈(S.installSeedEdges separate).used.edges ↔
      ∃ o∈Leaf.occurrences F,S.IsInternal o ∧ S.hostName o=e.val := by
  change e∈S.seedOccurrences.attach.map S.seedEdge ↔ _
  constructor
  · intro m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    have h := S.mem_seed_occurrences.mp a.property
    exact ⟨a.val,h.1,h.2,(S.seed_edge_name a).symm⟩
  · rintro ⟨o,here,inside,name⟩
    let a : {o // o∈S.seedOccurrences} := ⟨o,S.mem_seed_occurrences.mpr ⟨here,inside⟩⟩
    exact List.mem_map.mpr ⟨a,List.mem_attach _ _,Subtype.ext ((S.seed_edge_name a).trans name)⟩

theorem install_seed_distinct (separate : S.DistinctOriginal) :
    (S.installSeedEdges separate).DistinctOriginal := separate

theorem install_seed_reserved (separate : S.DistinctOriginal) :
    (S.installSeedEdges separate).Reserved := by
  intro i x y hx hy xy
  obtain ⟨e,em,dir⟩ := xy
  let o : Leaf.Occurrence F := ⟨i,e⟩
  have orig : o∈Leaf.occurrences F := Leaf.occurs_iff.mpr em
  have live : S.IsInternal o := by
    change e.low∈S.live i ∧ e.high∈S.live i
    rcases dir with ⟨p,q⟩ | ⟨p,q⟩
    · exact ⟨p ▸ hx,q ▸ hy⟩
    · exact ⟨q ▸ hy,p ▸ hx⟩
  let a : {o // o∈S.seedOccurrences} := ⟨o,S.mem_seed_occurrences.mpr ⟨orig,live⟩⟩
  let v := S.seedEdge a
  have pay : v∈(S.installSeedEdges separate).used.edges :=
    (S.install_seed_mem separate v).mpr ⟨o,orig,live,(S.seed_edge_name a).symm⟩
  have ord : Orientation.name (v.low,v.high)=v.val := by
    have le : v.low.val≤v.high.val := Nat.le_of_lt v.property
    unfold Orientation.name
    rw [ite_eq_left le]
    rfl
  have same := (S.seed_edge_name a).symm.trans ord.symm
  have host := Leaf.sorted_name_inj same
  change ((S.placement i).image e.low=v.low ∧ (S.placement i).image e.high=v.high) ∨
    ((S.placement i).image e.low=v.high ∧ (S.placement i).image e.high=v.low) at host
  refine ⟨v,pay,?_⟩
  rcases dir with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q]
  · exact host
  · rcases host with ⟨p,q⟩ | ⟨p,q⟩
    · exact .inr ⟨q,p⟩
    · exact .inl ⟨q,p⟩

end BHPT.SmallCore.BlockEligibility.State
