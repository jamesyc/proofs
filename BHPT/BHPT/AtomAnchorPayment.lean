module
public import BHPT.AtomAnchorQueryGeometry

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

def edgesAtAnchor (L : List (Fin v)) (y : Fin v) (neq : ∀ x∈L,x≠y) : List (Edge v) :=
  L.attach.map (fun x => Edge.ofDistinct x.val y (neq x.val x.property))

theorem edges_at_anchor_length (L : List (Fin v)) (y : Fin v) (neq : ∀ x∈L,x≠y) :
    (edgesAtAnchor L y neq).length=L.length := by
  simp only [edgesAtAnchor,List.length_map,List.length_attach]

theorem edges_at_anchor_receipt (L : List (Fin v)) (y : Fin v) (neq : ∀ x∈L,x≠y) (x : Fin v) (m : x∈L) :
    Edge.ofDistinct x y (neq x m)∈edgesAtAnchor L y neq :=
  List.mem_map.mpr ⟨⟨x,m⟩,List.mem_attach L ⟨x,m⟩,rfl⟩

theorem edges_at_anchor_distinct (L : List (Fin v)) (y : Fin v) (neq : ∀ x∈L,x≠y) (nd : L.Nodup) :
    (edgesAtAnchor L y neq).Nodup := by
  have hn : (L.attach.map Subtype.val).Nodup := by simpa only [List.attach_map_subtype_val] using nd
  have no : L.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ h e => h (congrArg Subtype.val e)) hn
  unfold edgesAtAnchor
  apply List.pairwise_map.mpr
  apply no.imp
  intro a b h e
  exact h (Subtype.ext (physical_adjacent_right_inj (g := 1) 0 (neq a.val a.property) (neq b.val b.property)
    (congrArg (physicalPort (g := 1)) e)))

def AnchorGuardStock.updated (S : AnchorGuardStock v g) (i : Fin g) (y : Fin v)
    (earlier direct : List (Fin v)) (en : ∀ x∈earlier,x≠y) (dn : ∀ x∈direct,x≠y)
    (newCharge : Nat) : AnchorGuardStock v g where
  fixedHubs := S.fixedHubs
  radius := S.radius
  newSlots j := if j=i then y::S.newSlots j else S.newSlots j
  liveDirect := S.liveDirect++edgesAtAnchor direct y dn
  allLinks := S.allLinks++edgesAtAnchor earlier y en
  charges := S.charges++List.replicate newCharge y
  pairCap := S.pairCap
  hostCap := S.hostCap

/-- A positive new-anchor choice has a literal fresh original
guest slot and one new paid physical edge per direct predecessor.
Bridge predecessors are charged as pair-uses but are not paid as
edges: their real edges remain in the subsequent atom. -/
theorem AnchorGuardStock.take_paid_step (S : AnchorGuardStock v g) (i : Fin g) (y : Fin v)
    (near earlier direct : List (Fin v)) (parentsNear : earlier ⊆ near) (directNear : direct ⊆ near)
    (safe : S.allowed i near earlier direct y=true)
    (Dnd : direct.Nodup) (oldSlots : List (Fin v)) (oldEdges : List (Edge v))
    (slotNo : (oldSlots++S.newSlots i).Nodup) (physicalNo : (oldEdges++S.liveDirect).Nodup)
    (slotFree : y∉oldSlots) (edgeFree : ∀ x∈direct,∀ p : x≠y,Edge.ofDistinct x y p∉oldEdges)
    (bump : Nat) :
    ∃ en : ∀ x∈earlier,x≠y,∃ dn : ∀ x∈direct,x≠y,
    let T := S.updated i y earlier direct en dn bump
    (oldSlots++T.newSlots i).Nodup ∧ (T.newSlots i).length=(S.newSlots i).length+1 ∧
    (oldEdges++T.liveDirect).Nodup ∧ T.liveDirect.length=S.liveDirect.length+direct.length ∧
    T.allLinks.length=S.allLinks.length+earlier.length ∧ T.charges.length=S.charges.length+bump := by
  have rules := AnchorGuardStock.rules safe
  have hidden (x : Fin v) (m : x∈near) : x≠y := by
    intro eq
    subst x
    exact rules.2.2.1 y m (radius_self _ _ _)
  let en := fun x m => hidden x (parentsNear m)
  let dn := fun x m => hidden x (directNear m)
  let T := S.updated i y earlier direct en dn bump
  have ys : y∉oldSlots++S.newSlots i := by
    intro m
    rcases List.mem_append.mp m with l|r
    · exact slotFree l
    · exact rules.1 r
  have ynd : (y::(oldSlots++S.newSlots i)).Nodup := List.nodup_cons.mpr ⟨ys,slotNo⟩
  have yP : (y::(oldSlots++S.newSlots i)).Perm (oldSlots++y::S.newSlots i) := List.perm_middle.symm
  have newN := edges_at_anchor_distinct direct y dn Dnd
  have add : ((oldEdges++S.liveDirect)++edgesAtAnchor direct y dn).Nodup := by
    refine List.nodup_append.mpr ⟨physicalNo,newN,?_⟩
    intro e em u um e_u
    obtain ⟨x,_,xe⟩ := List.mem_map.mp um
    have p : Edge.ofDistinct x.val y (dn x.val x.property)∈oldEdges++S.liveDirect :=
      (xe.trans e_u.symm).symm ▸ em
    rcases List.mem_append.mp p with o|l
    · exact edgeFree x.val x.property (dn x.val x.property) o
    · exact rules.2.2.2.2.1 x.val x.property
        (old_neighbors_cover S.liveDirect x.val y (dn x.val x.property) l)
  refine ⟨en,dn,?_,?_,?_,?_,?_,?_⟩
  · simpa [AnchorGuardStock.updated] using yP.nodup_iff.mp ynd
  · simp [AnchorGuardStock.updated]
  · simpa only [AnchorGuardStock.updated,List.append_assoc] using add
  · simp only [AnchorGuardStock.updated,List.length_append,edges_at_anchor_length]
  · simp only [AnchorGuardStock.updated,List.length_append,edges_at_anchor_length]
  · simp only [AnchorGuardStock.updated,List.length_append,List.length_replicate]

end BHPT.AtomPrep.PinMerge
