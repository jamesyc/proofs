module
public import BHPT.SmallCoreOwnerCandidates
public import BHPT.SmallCoreCoreFrames

@[expose] public section

/-! The diffuse owner graph is on actual guest labels. Its initial
placements are a single original block state, with no paid edges.
The owner neighbors and membership used in subsequent placement and
Hall are obtained from this same roster. -/
namespace BHPT.SmallCore.DiffuseOwner
open BlockEligibility
variable {b : Nat}

/-- The abstract rows of the owner design index distinct original guests. -/
structure Labels (b : Nat) where
  name : Fin (b/100)→Fin b
  injective : ∀ {i j},name i=name j→i=j

namespace Labels

def ofList (L : List (Fin b)) (nd : L.Nodup) (many : b/100≤L.length) : Labels b where
  name i := L.get ⟨i.val,Nat.lt_of_lt_of_le i.isLt many⟩
  injective {i j} h := by
    apply Fin.ext
    exact nd.getElem_inj.mp h

theorem listed (L : List (Fin b)) (nd : L.Nodup) (many : b/100≤L.length) (i : Fin (b/100)) :
    (ofList L nd many).name i∈L := List.get_mem _ _

variable (A : Labels b) (D : OwnerDesign b)

def all : List (Fin b) := (List.finRange (b/100)).map A.name

def roster (x : Fin b) : List (Fin b) := (row D.trace x).map A.name

theorem all_nodup : A.all.Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (A.injective eq)) (List.nodup_finRange _)

@[simp] theorem all_count : A.all.length=b/100 := by simp [all]

theorem all_iff (i : Fin b) : i∈A.all↔∃ o,A.name o=i := by simp [all]

theorem roster_nodup (x : Fin b) : (A.roster D x).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (A.injective eq)) (D.distinct x)

@[simp] theorem roster_count (x : Fin b) : (A.roster D x).length=8 := by simp [roster,D.eight]

@[simp] theorem roster_name (x : Fin b) (o : Fin (b/100)) :
    A.name o∈A.roster D x↔o∈row D.trace x := by
  constructor
  · intro h
    obtain ⟨p,pm,e⟩ := List.mem_map.mp h
    exact A.injective e ▸ pm
  · exact fun h => List.mem_map.mpr ⟨o,h,rfl⟩

theorem roster_all {x i : Fin b} (h : i∈A.roster D x) : i∈A.all := by
  obtain ⟨o,_,eq⟩ := List.mem_map.mp h
  exact (A.all_iff i).mpr ⟨o,eq⟩

theorem owned_exact (o : Fin (b/100)) :
    ownedBy (A.roster D) (A.name o)=D.homes o := by
  unfold ownedBy OwnerDesign.homes ownerNeighbors
  apply List.filter_congr
  intro x _
  simp only [A.roster_name D]

theorem owned_capacity (i : Fin b) : (ownedBy (A.roster D) i).length≤2000 := by
  by_cases h : ∃ o,A.name o=i
  · obtain ⟨o,rfl⟩ := h
    rw [A.owned_exact D o]
    exact D.capacity o
  · have no : ownedBy (A.roster D) i=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x bad
      exact h ((A.all_iff i).mp (A.roster_all D ((owned_by_iff _ _ _).mp bad)))
    simp [no]

theorem neighbors_exact (X : List (Fin b)) :
    (Hall.neighbors (fun x i => i∈A.roster D x) X A.all).Perm
      ((neighborSet D.trace X).map A.name) := by
  have nd : ((neighborSet D.trace X).map A.name).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (A.injective eq))
      ((List.nodup_finRange _).filter _)
  apply (List.perm_ext_iff_of_nodup
    (Hall.neighbors_nodup (fun x i => i∈A.roster D x) X A.all_nodup) nd).mpr
  intro i
  rw [Hall.mem_neighbors]
  constructor
  · rintro ⟨_,x,xm,h⟩
    obtain ⟨o,om,e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨o,(neighborSet_mem D.trace X o).mpr ⟨x,xm,om⟩,e⟩
  · intro h
    obtain ⟨o,om,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,xm,e⟩ := (neighborSet_mem D.trace X o).mp om
    exact ⟨(A.all_iff _).mpr ⟨o,rfl⟩,x,xm,(A.roster_name D x o).mpr e⟩

theorem expands (X : List (Fin b)) (nd : X.Nodup) (small : expansionCeiling*X.length≤b) :
    3*X.length≤(Hall.neighbors (fun x i => i∈A.roster D x) X A.all).length := by
  rw [(A.neighbors_exact D X).length_eq,List.length_map]
  exact D.expands X nd small

variable {F : Family b}

structure Seed (F : Family b) (i : Fin b) where
  sites : List (Fin (F i).order)
  distinct : sites.Nodup
  independent : ∀ x y,x∈sites→y∈sites→¬(F i).graph.Adj x y
  place : PartialEmbedding (F i).graph (Edge.graphComplete b) sites

def Seed.empty (i : Fin b) : Seed F i where
  sites := []
  distinct := List.nodup_nil
  independent _ _ h _ := False.elim (List.not_mem_nil h)
  place := ⟨fun _ => i,fun h _ _ => False.elim (List.not_mem_nil h),
    fun h _ _ => False.elim (List.not_mem_nil h)⟩

variable (P : IndependentSupply (fun o => F (A.name o)))

noncomputable def ownerSeed (o : Fin (b/100)) : Seed F (A.name o) :=
  ⟨D.chosenSites P o,D.chosenSites_nd P o,
    fun _ _ hx hy => D.chosenSites_independent P o hx hy,D.originalPreplacement P o⟩

noncomputable def seed (i : Fin b) : Seed F i := by
  classical
  exact if h : ∃ o,A.name o=i then
    (Classical.choose_spec h) ▸ A.ownerSeed D P (Classical.choose h)
  else Seed.empty i

theorem seed_owner (o : Fin (b/100)) :
    A.seed D P (A.name o)=A.ownerSeed D P o := by
  classical
  let yes : ∃ p,A.name p=A.name o := ⟨o,rfl⟩
  have e : Classical.choose yes=o := A.injective (Classical.choose_spec yes)
  unfold seed
  rw [dite_eq_left yes]
  have exactTransport (u : Fin (b/100)) (f : A.name u=A.name o) (uEq : u=o) :
      (f ▸ A.ownerSeed D P u)=A.ownerSeed D P o := by
    subst u
    rfl
  exact exactTransport _ _ e

theorem seed_other (i : Fin b) (h : i∉A.all) : A.seed D P i=Seed.empty i := by
  unfold seed
  rw [dite_eq_right (fun ex => h ((A.all_iff _).mpr ex))]

noncomputable def initial : State F where
  live i := (A.seed D P i).sites
  distinct i := (A.seed D P i).distinct
  placement i := (A.seed D P i).place
  used := ⟨[],List.nodup_nil⟩

theorem initial_live (o : Fin (b/100)) :
    (A.initial D P).live (A.name o)=D.chosenSites P o := by
  change (A.seed D P (A.name o)).sites=_
  rw [A.seed_owner D P]
  rfl

theorem initial_occupied (o : Fin (b/100)) (x : Fin b) :
    x∈(A.initial D P).occupied (A.name o)↔o∈row D.trace x := by
  change x∈(A.seed D P (A.name o)).sites.map (A.seed D P (A.name o)).place.image↔_
  rw [A.seed_owner D P]
  exact (D.occupied_exact P o x).trans (D.homes_mem o x)

theorem initial_other (i : Fin b) (h : i∉A.all) : (A.initial D P).live i=[] := by
  change (A.seed D P i).sites=[]
  rw [A.seed_other D P i h]
  rfl

@[simp] theorem initial_no_edges : (A.initial D P).used.edges=[] := rfl

theorem initial_reserved : (A.initial D P).Reserved := by
  intro i x y hx hy ed
  exact False.elim ((A.seed D P i).independent x y hx hy ed)

theorem initial_distinct_original : (A.initial D P).DistinctOriginal := by
  intro a f am _ alive _ _
  have e : (F a.1).graph.Adj a.2.low a.2.high :=
    ⟨a.2,Leaf.occurs_iff.mp am,.inl ⟨rfl,rfl⟩⟩
  exact False.elim ((A.seed D P a.1).independent _ _ alive.1 alive.2 e)

theorem initial_protected : (A.initial D P).Protected (A.roster D) := by
  intro v x ne
  unfold State.ownersAt roster
  rw [List.filter_map,List.length_map]
  have same : (row D.trace v).filter
      (fun o => decide (x∈(A.initial D P).occupied (A.name o)))=
      (row D.trace v).filter (fun o => decide (o∈row D.trace x)) := by
    apply List.filter_congr
    intro o _
    simp only [A.initial_occupied D P]
  erw [same]
  exact D.codegree ne.symm

theorem initial_site_at (i x : Fin b) (owner : i∈A.roster D x) :
    ∃ u∈(A.initial D P).live i,((A.initial D P).placement i).image u=x := by
  obtain ⟨o,om,rfl⟩ := List.mem_map.mp owner
  exact List.mem_map.mp ((A.initial_occupied D P o x).mpr om)

end Labels
end BHPT.SmallCore.DiffuseOwner
