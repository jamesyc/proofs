module
public import BHPT.SmallCoreRegularPrimaryJoin

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def priorPrimaryContacts (E : List (Edge (m+1+p))) (x : Fin (m+1)) :
    List (Fin (m+1+p)) :=
  Z.donorLabels.filter (fun y => decide (Orientation.name (activeHost p x,y)∈E.map Subtype.val))

theorem mem_priorPrimaryContacts (E : List (Edge (m+1+p))) (x : Fin (m+1)) (y : Fin (m+1+p)) :
    y∈Z.priorPrimaryContacts E x ↔ y∈Z.donorLabels ∧ Orientation.name (activeHost p x,y)∈E.map Subtype.val := by
  simp [priorPrimaryContacts]

private theorem orient_pair (Q : binQuota n F m D) {x y : Fin (m+1)}
    (xu : x∈excluded F m D) (yu : y∈excluded F m D) (ne : x≠y) :
    y∈Q.outgoingHeads x ∨ x∈Q.outgoingHeads y := by
  let e := Edge.ofDistinct x y ne
  have hx : endpoint e x := ofDistinct_incident ne
  have hy : endpoint e y := by
    rw [←other_ofDistinct ne]
    exact other_is_endpoint x e
  have ev : e∈((Edge.graphComplete (m+1)).induce (excluded F m D)).edges := by
    apply (Graph.mem_induce _ _ _).mpr
    refine ⟨Edge.mem_complete _,?_⟩
    rcases hx with a|a <;> rcases hy with b|b
    · exact False.elim (ne (a.trans b.symm))
    · exact ⟨a ▸ xu,b ▸ yu⟩
    · exact ⟨b ▸ yu,a ▸ xu⟩
    · exact False.elim (ne (a.trans b.symm))
  let f : {e // e∈((Edge.graphComplete (m+1)).induce (excluded F m D)).edges} := ⟨e,ev⟩
  have tail : Q.tail f=x ∨ Q.tail f=y := by
    have g := (endpoint_left_or_other hx).mp (Q.tail_incident f)
    rwa [other_ofDistinct ne] at g
  rcases tail with tx|ty
  · have fo := Q.outgoing_mem.mpr tx
    refine .inl (List.mem_map.mpr ⟨f,fo,?_⟩)
    exact (Q.outgoing_head_names fo).1.trans (other_ofDistinct ne)
  · have fo := Q.outgoing_mem.mpr ty
    refine .inr (List.mem_map.mpr ⟨f,fo,?_⟩)
    have h := (endpoint_left_or_other hy).mp hx
    exact (Q.outgoing_head_names fo).1.trans (h.resolve_left ne).symm

def primaryRequested (Q : binQuota n F m D) (K : Fin (m+1)→List (Fin (m+1+p)))
    (e : Edge (m+1+p)) : Prop :=
  ∃ x∈excluded F m D,∃ y∈Z.paymentHeads Q x (K x),
    e.val=Orientation.name (activeHost p x,y)

/-- K holds actual occupied secondary addresses, including those
without an already paid edge to the primary. Those addresses must
not be grafted again even when their primary edge remains live. -/
noncomputable def primaryFringeEdges (Q : binQuota n F m D)
    (K : Fin (m+1)→List (Fin (m+1+p))) : List (Edge (m+1+p)) := by
  classical
  exact (Edge.complete _).filter (fun e => decide (Z.primaryRequested Q K e))

theorem mem_primaryFringeEdges (Q : binQuota n F m D) (K : Fin (m+1)→List (Fin (m+1+p)))
    (e : Edge (m+1+p)) : e∈Z.primaryFringeEdges Q K ↔ Z.primaryRequested Q K e := by
  classical
  simp [primaryFringeEdges,Edge.mem_complete]

theorem primary_fringe_fresh (Q : binQuota n F m D) (E : List (Edge (m+1+p)))
    (K : Fin (m+1)→List (Fin (m+1+p))) (Ksub : ∀ x,K x⊆Z.donorLabels)
    (nd : E.Nodup)
    (oldOnly : ∀ x∈excluded F m D,∀ y∈Z.fringeLabels,
      Orientation.name (activeHost p x,y)∈E.map Subtype.val→y∈K x) :
    (E++Z.primaryFringeEdges Q K).Nodup := by
  have n (e : Edge (m+1+p)) (em : e∈Z.primaryFringeEdges Q K) : e∉E := by
    obtain ⟨x,xu,y,ym,nm⟩ := (Z.mem_primaryFringeEdges Q K e).mp em
    intro eold
    have paid : Orientation.name (activeHost p x,y)∈E.map Subtype.val :=
      nm ▸ List.mem_map.mpr ⟨e,eold,rfl⟩
    have v := Z.payment_heads_valid Q xu (Ksub x) ym
    exact v.2.2 (oldOnly x xu y v.1 paid)
  exact List.nodup_append.mpr ⟨nd,(Edge.graphComplete _).nodup.filter _,
    fun a am b bm eq => n b bm (eq ▸ am)⟩

theorem primary_fringe_covered_or_donor (Q : binQuota n F m D) (E : List (Edge (m+1+p)))
    (K : Fin (m+1)→List (Fin (m+1+p))) (Ksub : ∀ x,K x⊆Z.donorLabels)
    (x : Fin (m+1)) (xu : x∈excluded F m D) (y : Fin (m+1+p)) (yf : y∈Z.fringeLabels)
    (ne : activeHost p x≠y) :
    Orientation.name (activeHost p x,y)∈(E++Z.primaryFringeEdges Q K).map Subtype.val ∨ y∈Z.donorLabels := by
  by_cases notDonor : y∈Z.donorLabels
  · exact Or.inr notDonor
  · apply Or.inl
    rw [List.map_append,List.mem_append]
    let e := Edge.ofDistinct (activeHost p x) y ne
    have n : e.val=Orientation.name (activeHost p x,y) := Leaf.name_ofDistinct ne
    by_cases isP : y∈primaryLabels F m p D
    · obtain ⟨z,zu,eq⟩ := List.mem_map.mp isP
      have nz : x≠z := fun h => ne ((congrArg (activeHost p) h).trans eq)
      apply Or.inr
      apply List.mem_map.mpr
      refine ⟨e,(Z.mem_primaryFringeEdges Q K e).mpr ?_,n⟩
      rcases orient_pair Q xu zu nz with goes|returns
      · exact ⟨x,xu,y,List.mem_append_left _ (List.mem_map.mpr ⟨z,goes,eq⟩),n⟩
      · exact ⟨z,zu,activeHost p x,List.mem_append_left _ (List.mem_map.mpr ⟨x,returns,rfl⟩),by
          rw [n,eq]
          exact (Orientation.name_swap (activeHost p x,y)).symm⟩
    · have skip : y∉K x := fun b => notDonor (Ksub x b)
      exact Or.inr (List.mem_map.mpr ⟨e,(Z.mem_primaryFringeEdges Q K e).mpr
          ⟨x,xu,y,List.mem_append_right _ (Hall.mem_without.mpr ⟨Hall.mem_without.mpr ⟨yf,isP⟩,skip⟩),n⟩,n⟩)

def exceptionAndPassive : List (Fin (m+1+p)) :=
  (Z.roster.debris.map (activeHost p))++((List.finRange p).map (fun x => x.natAdd (m+1)))

theorem fringe_address_trichotomy {x : Fin (m+1+p)} (xm : x∈Z.fringeLabels) :
    x∈primaryLabels F m p D ∨ x∈Z.donorLabels ∨ x∈Z.exceptionAndPassive := by
  rcases List.mem_append.mp xm with first|passive
  · obtain ⟨y,ym,rfl⟩ := List.mem_map.mp first
    rcases List.mem_append.mp ym with primary|rest
    · exact .inl (List.mem_map.mpr ⟨y,primary,rfl⟩)
    · rcases List.mem_append.mp rest with donor|ex
      · exact .inr (.inl (List.mem_map.mpr ⟨y,donor,rfl⟩))
      · exact .inr (.inr (List.mem_append_left _ (List.mem_map.mpr ⟨y,ex,rfl⟩)))
  · exact .inr (.inr (List.mem_append_right _ passive))

/-- After the exact exceptional/passive cut and original primary
rejoin, every still-needed fringe edge has a live donor endpoint.
This uses the original host partition, without identifying distinct
occurrences having the same leaf-parent count. -/
theorem fringe_tail_donor (Q : binQuota n F m D) (E : List (Edge (m+1+p)))
    (K : Fin (m+1)→List (Fin (m+1+p))) (Ksub : ∀ x,K x⊆Z.donorLabels)
    (exDone : ∀ x∈Z.exceptionAndPassive,∀ y∈Z.exceptionAndPassive,x≠y→
      Orientation.name (x,y)∈E.map Subtype.val)
    (x y : Fin (m+1+p)) (xf : x∈Z.fringeLabels) (yf : y∈Z.fringeLabels)
    (ne : x≠y) (fresh : Orientation.name (x,y)∉(E++Z.primaryFringeEdges Q K).map Subtype.val) :
    x∈Z.donorLabels ∨ y∈Z.donorLabels := by
  rcases Z.fringe_address_trichotomy xf with xp|xd|xe
  · obtain ⟨a,au,rfl⟩ := List.mem_map.mp xp
    exact .inr ((Z.primary_fringe_covered_or_donor Q E K Ksub a au y yf ne).resolve_left fresh)
  · exact .inl xd
  · rcases Z.fringe_address_trichotomy yf with yp|yd|ye
    · obtain ⟨b,bu,rfl⟩ := List.mem_map.mp yp
      have not : Orientation.name (activeHost p b,x)∉(E++Z.primaryFringeEdges Q K).map Subtype.val :=
        fun h => fresh ((Orientation.name_swap (x,activeHost p b)) ▸ h)
      exact .inl ((Z.primary_fringe_covered_or_donor Q E K Ksub b bu x xf ne.symm).resolve_left not)
    · exact .inr yd
    · exact False.elim (fresh (by rw [List.map_append]; exact List.mem_append_left _ (exDone x xe y ye ne)))

end BHPT.SmallCore.Regular.Layout
