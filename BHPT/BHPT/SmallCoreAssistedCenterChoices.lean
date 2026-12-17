module
public import BHPT.SmallCoreAssistedChosen

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- The genuine next-core-vertex palette masks busy centers and reserved
guard labels before applying actual injectivity and physical adjacency.
A passed numerical guard records a positive denominator, not a free draw. -/
noncomputable def centerChoices {T : Tree} {A : Graph w} {live : List (Fin T.order)}
    (P : PartialEmbedding T.graph A live) (x : Fin T.order) (Q banned : List (Fin w)) :
    List (Fin w) :=
  forestChoices P x (maskForest Q banned)

theorem center_choices_sub {T : Tree} {A : Graph w} {live : List (Fin T.order)}
    (P : PartialEmbedding T.graph A live) (x : Fin T.order) (Q banned : List (Fin w)) :
    centerChoices P x Q banned⊆Q := by
  intro y ym
  exact (mem_maskForest.mp (mem_forestChoices.mp ym).1).1

def centerOccupied {T : Tree} {A : Graph w} {live : List (Fin T.order)}
    (P : PartialEmbedding T.graph A live) (Q : List (Fin w)) : List (Fin w) :=
  (live.map P.image).filter (fun x => decide (x∈Q))

/-- Center-stage one-vertex exposure: source-order at most one prior
neighbor. The proof counts each actual old edge to its physical parent,
even if multiple paper exclusions overlap. -/
theorem center_choices_lower {T : Tree} {B : Graph w} {live : List (Fin T.order)}
    {paid : List (Edge w)} (P : PartialEmbedding T.graph (debitForest B paid) live)
    (x : Fin T.order) (Q reserved : List (Fin w)) (nd : Q.Nodup)
    (past : ∀ u∈live,∀ v∈live,T.graph.Adj x u→T.graph.Adj x v→u=v)
    (noneNull : ∀ v∈live,T.graph.Adj x v→∀ a∈Q,P.image v≠a→B.Adj (P.image v) a)
    (floor loss : Nat) (room : floor+reserved.length+(centerOccupied P Q).length+loss+1≤Q.length)
    (lossOK : ∀ v∈live,T.graph.Adj x v→(debitTargets paid (P.image v)).length≤loss) :
    floor≤(centerChoices P x Q reserved).length := by
  classical
  have cover (L : List (Fin w)) (sub : L⊆Q) (lND : L.Nodup)
      (large : floor+reserved.length+(centerOccupied P Q).length≤L.length)
      (inc : ∀ a∈L,∀ v∈live,T.graph.Adj x v→(debitForest B paid).Adj a (P.image v)) :
      floor≤(centerChoices P x Q reserved).length := by
    let bad := reserved++centerOccupied P Q
    have l := maskForest_length (R:=L) (banned:=bad) lND
    have inside : maskForest L bad⊆centerChoices P x Q reserved := by
      intro a am
      obtain ⟨inL,free⟩ := mem_maskForest.mp am
      refine mem_forestChoices.mpr ⟨mem_maskForest.mpr
        ⟨sub inL,fun e => free (List.mem_append_left _ e)⟩,
        fun e => free (List.mem_append_right _ (List.mem_filter.mpr ⟨e,decide_eq_true (sub inL)⟩)),inc a inL⟩
    have cnt := (maskForest_nodup (banned:=bad) lND).length_le_of_subset inside
    change L.length≤(maskForest L bad).length+bad.length at l
    have size : bad.length=reserved.length+(centerOccupied P Q).length := by simp [bad]
    rw [size] at l
    omega
  by_cases pre : ∃ u∈live,T.graph.Adj x u
  · obtain ⟨u,um,xu⟩ := pre
    let shut := P.image u::debitTargets paid (P.image u)
    let actual := maskForest Q shut
    have cap := lossOK u um xu
    have keep := maskForest_length (R:=Q) (banned:=shut) nd
    change Q.length≤actual.length+shut.length at keep
    simp only [shut,List.length_cons] at keep
    apply cover actual (fun _ e => (mem_maskForest.mp e).1) (maskForest_nodup nd) (by omega)
    intro a aa v vm xv
    have eq := past u um v vm xu xv
    subst v
    obtain ⟨aQ,notPaid⟩ := mem_maskForest.mp aa
    have dif : P.image u≠a := fun h => notPaid (List.mem_cons.mpr (.inl h.symm))
    have old := noneNull u um xu a aQ dif
    have en := Graph.mem_edge_of_adj dif old
    have available : (debitForest B paid).Adj (P.image u) a := by
      have fresh : Edge.ofDistinct (P.image u) a dif∉paid := fun hit => notPaid
        (List.mem_cons_of_mem _ (incident_target
          (List.mem_map.mpr ⟨_,hit,Leaf.name_ofDistinct dif⟩)))
      have endA : endpoint (Edge.ofDistinct (P.image u) a dif) a := by
        have hh := other_is_endpoint (P.image u) (Edge.ofDistinct (P.image u) a dif)
        simpa only [other_ofDistinct dif] using hh
      exact edge_from_both _ (mem_debitForest.mpr ⟨en,fresh⟩)
        (ofDistinct_incident dif) endA dif
    exact (debitForest B paid).adj_symm available
  · exact cover Q (fun _ h => h) nd (by omega) (fun _ _ v vm hit => False.elim (pre ⟨v,vm,hit⟩))

/-- The next physical center address is selected from the exact admitted
palette and gives a native extension, not just a count of locations. -/
theorem place_center {T : Tree} {A : Graph w} {live : List (Fin T.order)}
    (P : PartialEmbedding T.graph A live) (x : Fin T.order) (new : x∉live)
    {Q banned : List (Fin w)} {a : Fin w} (choice : a∈centerChoices P x Q banned) :
    ∃ next : PartialEmbedding T.graph A (x::live),next.image x=a ∧
      (∀ y∈live,next.image y=P.image y) ∧ a∈Q ∧ a∉banned := by
  obtain ⟨ok,fresh,adj⟩ := mem_forestChoices.mp choice
  have hh := mem_maskForest.mp ok
  exact ⟨P.grow x a new fresh adj,P.grow_self new fresh adj,
    fun _ ym => P.grow_old new fresh adj ym,hh.1,hh.2⟩

end BHPT.SmallCore.Assisted
