module
public import BHPT.AtomAnchorPrefix

@[expose] public section

namespace BHPT.AtomPrep

open PinMerge Coins Nibble
variable {T : Tree} {K v g k : Nat}

theorem AnchorPrefix.direct_in_earlier {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (hk : k<D.newOrder.length) : A.directLabels hk ⊆ A.earlierLabels hk := by
  intro x m
  obtain ⟨y,ym,e⟩ := List.mem_map.mp m
  exact List.mem_map.mpr ⟨y,List.mem_append_left _ ym,e⟩

theorem AnchorPrefix.earlier_in_guard {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (hk : k<D.newOrder.length) : A.earlierLabels hk ⊆ A.predecessorGuard hk := by
  intro x m
  exact List.mem_append_left _ (List.mem_append_right _ m)

/-- One exact original source vertex advances the prefix and
physical/slot banks. The received lists have distinct ownership:
only direct predecessors pay physical edges, whereas every
activation increases one logical pair-use. -/
structure OriginalAnchorReceipt {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (S : AnchorGuardStock v g) (i : Fin g) (tags : AnchorTags v g)
    (hk : k<D.newOrder.length) (oldSlots : List (Fin v)) (oldEdges : List (Edge v)) (charge : Nat) where
  site : Fin v
  positive : 0<S.law tags i (A.predecessorGuard hk) (A.earlierLabels hk) (A.directLabels hk) site
  allowed : S.allowed i (A.predecessorGuard hk) (A.earlierLabels hk) (A.directLabels hk) site=true
  fresh : site∉A.placedLabels
  earlierNe : ∀ x∈A.earlierLabels hk,x≠site
  directNe : ∀ x∈A.directLabels hk,x≠site
  slots : (oldSlots++(S.updated i site (A.earlierLabels hk) (A.directLabels hk) earlierNe directNe charge).newSlots i).Nodup
  edges : (oldEdges++(S.updated i site (A.earlierLabels hk) (A.directLabels hk) earlierNe directNe charge).liveDirect).Nodup
  pairStock : ∀ x y,labelMultiplicity (oldNeighbors
      (S.updated i site (A.earlierLabels hk) (A.directLabels hk) earlierNe directNe charge).allLinks x) y≤S.pairCap

def OriginalAnchorReceipt.nextStock {D : AnchorTopology T K} {A : AnchorPrefix D k v}
    {S : AnchorGuardStock v g} {i : Fin g} {tags : AnchorTags v g}
    {hk : k<D.newOrder.length} {oldSlots : List (Fin v)} {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt A S i tags hk oldSlots oldEdges charge) : AnchorGuardStock v g :=
  S.updated i R.site (A.earlierLabels hk) (A.directLabels hk) R.earlierNe R.directNe charge

def OriginalAnchorReceipt.nextPrefix {D : AnchorTopology T K} {A : AnchorPrefix D k v}
    {S : AnchorGuardStock v g} {i : Fin g} {tags : AnchorTags v g}
    {hk : k<D.newOrder.length} {oldSlots : List (Fin v)} {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt A S i tags hk oldSlots oldEdges charge) (good : D.Sound) :
    AnchorPrefix D (k+1) v :=
  A.extend good hk R.site R.fresh

theorem AnchorPrefix.choose_next_original {D : AnchorTopology T K} (A : AnchorPrefix D k v)
    (S : AnchorGuardStock v g) (i : Fin g) (tags : AnchorTags v g)
    (good : D.Sound) (hk : k<D.newOrder.length) (v0 : 0<v)
    (C ε : Rat) (bounds : tags.Bounded C)
    (full : Box (anchorSum (tags.raw i (A.directLabels hk))-(v:Rat)) (ε*(v:Rat)))
    (fit : ε*(v:Rat)+((S.targets i (A.predecessorGuard hk) (A.earlierLabels hk)
      (A.directLabels hk)).length:Rat)*C^4≤(v:Rat)/2)
    (oldSlots : List (Fin v)) (oldEdges : List (Edge v))
    (oldSlotZero : ∀ y∈oldSlots,tags.slot i y=0)
    (oldDirectZero : ∀ x∈A.directLabels hk,∀ y,∀ (d : x≠y),Edge.ofDistinct x y d∈oldEdges→tags.direct x y=0)
    (oldCover : ∀ x∈D.old,A.label x∈oldSlots)
    (currentCover : ∀ x∈D.newOrder.take k,A.label x∈S.newSlots i)
    (slotNo : (oldSlots++S.newSlots i).Nodup)
    (physicalNo : (oldEdges++S.liveDirect).Nodup)
    (pairCredit : ∀ x y,labelMultiplicity (oldNeighbors S.allLinks x) y≤S.pairCap) (charge : Nat) :
    Nonempty (OriginalAnchorReceipt A S i tags hk oldSlots oldEdges charge) := by
  let near := A.predecessorGuard hk
  let E := A.earlierLabels hk
  let B := A.directLabels hk
  have r := good.earlierSmall (D.current k hk)
  have two : B.length≤2 := by
    simp only [AnchorTopology.earlier,List.length_append] at r
    change ((D.direct (D.current k hk)).map A.label).length≤2
    rw [List.length_map]
    omega
  have anc := A.earlier_in_guard hk
  have ancD := List.Subset.trans (A.direct_in_earlier hk) anc
  have W := S.actual_law tags i near E B C ε bounds v0 two full fit oldSlots oldEdges
    oldSlotZero oldDirectZero ancD
  obtain ⟨u,up⟩ := W.2.2.2
  obtain ⟨allowed,oldFree,newFree,neq⟩ := W.2.2.1 u up
  have fresh : u∉A.placedLabels := by
    intro y
    rcases List.mem_append.mp (A.placed_from_slot_banks _ _ oldCover currentCover y) with ro|rn
    · exact oldFree ro
    · exact newFree rn
  have e (x : Fin v) (m : x∈B) (d : x≠u) : Edge.ofDistinct x u d∉oldEdges := by
    obtain ⟨n,l⟩ := neq x m
    exact fun t => l (List.mem_append_left _ t)
  have nd := A.earlier_labels_nodup good hk
  have dnd : B.Nodup := by
    have p := List.nodup_append.mp (show (B++(D.bridge (D.current k hk)).map A.label).Nodup by
      simpa only [B,AnchorPrefix.directLabels,AnchorPrefix.earlierLabels,AnchorTopology.earlier,List.map_append] using nd)
    exact p.1
  obtain ⟨en,dn,stockS,_,stockE,_,_,_⟩ :=
    S.take_paid_step i u near E B anc ancD allowed dnd oldSlots oldEdges slotNo physicalNo oldFree e charge
  exact ⟨⟨u,up,allowed,fresh,en,dn,stockS,stockE,S.pair_cap_preserved i u near E B allowed nd en pairCredit⟩⟩

theorem OriginalAnchorReceipt.previous_labels_preserved {D : AnchorTopology T K} {A : AnchorPrefix D k v}
    {S : AnchorGuardStock v g} {i : Fin g} {tags : AnchorTags v g}
    {hk : k<D.newOrder.length} {oldSlots : List (Fin v)} {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt A S i tags hk oldSlots oldEdges charge) (good : D.Sound)
    {x : Fin T.order} (m : x∈D.placedIDs k) :
    (R.nextPrefix good).label x=A.label x :=
  A.extend_keeps_old good hk R.site R.fresh m

theorem OriginalAnchorReceipt.current_coverage {D : AnchorTopology T K} {A : AnchorPrefix D k v}
    {S : AnchorGuardStock v g} {i : Fin g} {tags : AnchorTags v g}
    {hk : k<D.newOrder.length} {oldSlots : List (Fin v)} {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt A S i tags hk oldSlots oldEdges charge) (good : D.Sound)
    (cover : ∀ x∈D.newOrder.take k,A.label x∈S.newSlots i) :
    ∀ x∈D.newOrder.take (k+1),(R.nextPrefix good).label x∈R.nextStock.newSlots i := by
  intro x m
  rw [List.take_succ_eq_append_getElem hk,List.mem_append,List.mem_singleton] at m
  rcases m with past|rfl
  · have eq := R.previous_labels_preserved good (List.mem_append_right D.old past)
    rw [eq]
    simpa [OriginalAnchorReceipt.nextStock,AnchorGuardStock.updated] using
      List.mem_cons_of_mem R.site (cover x past)
  · simp [OriginalAnchorReceipt.nextPrefix,OriginalAnchorReceipt.nextStock,AnchorPrefix.extend,
      AnchorGuardStock.updated,AnchorTopology.current]

end BHPT.AtomPrep
