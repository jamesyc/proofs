module
public import BHPT.SmallCoreSpecialSplice

@[expose] public section
namespace BHPT.SmallCore

def debitTargets (E : List (Edge w)) (x : Fin w) : List (Fin w) :=
  (E.filter (fun e => decide (x=(Edge.low e) ∨ x=(Edge.high e)))).map (other x)

theorem incident_target {E : List (Edge w)} {x y : Fin w}
    (old : Orientation.name (x,y)∈E.map Subtype.val) : y∈debitTargets E x := by
  obtain ⟨e,em,en⟩ := List.mem_map.mp old
  have es : Orientation.name ((Edge.low e),(Edge.high e))=e.val := by
    have lo : (Edge.low e).val≤(Edge.high e).val := Nat.le_of_lt e.property
    rw [Orientation.name,ite_eq_left lo]
    rfl
  rcases Leaf.sorted_name_inj (es.trans en) with ⟨a,b⟩|⟨a,b⟩
  · refine List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨em,decide_eq_true (.inl a.symm)⟩,?_⟩
    rw [←a]
    have ne : (Edge.low e)≠(Edge.high e) := Edge.low_ne_high e
    simpa [other,ne.symm] using b
  · refine List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨em,decide_eq_true (.inr b.symm)⟩,?_⟩
    rw [←b]
    simpa [other, (Edge.low_ne_high e).symm] using a

namespace Regular.Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

noncomputable def internalPeers (a : Host (m:=m) (p:=p)) : List (Host (m:=m) (p:=p)) :=
  ((Z.selected.filter (fun B => decide (a∈B.map (activeHost p)))).flatten).map (activeHost p)

theorem internal_peer {x y : Host (m:=m) (p:=p)}
    (used : Orientation.name (x,y)∈Z.internalDebits.map Subtype.val) :
    y∈Z.internalPeers x := by
  obtain ⟨B,bm,u,um,v,vm,ux,vy⟩ := Z.internal_support (Z.hit_internal_name used)
  exact List.mem_map.mpr ⟨v,List.mem_flatten_of_mem (List.mem_filter.mpr
    ⟨bm,decide_eq_true (List.mem_map.mpr ⟨u,um,ux⟩)⟩) vm,vy⟩

theorem internal_peers_length (a : Host (m:=m) (p:=p)) :
    (Z.internalPeers a).length≤width n R := by
  let L := Z.selected.filter (fun B => decide (a∈B.map (activeHost p)))
  have unique {B C : List (Fin (m+1))} (bm : B∈L) (cm : C∈L) : B=C := by
    obtain ⟨b,hm⟩ := List.mem_filter.mp bm
    obtain ⟨c,hn⟩ := List.mem_filter.mp cm
    obtain ⟨u,um,e⟩ := List.mem_map.mp (of_decide_eq_true hm)
    obtain ⟨v,vm,f⟩ := List.mem_map.mp (of_decide_eq_true hn)
    have eq : u=v := Fin.ext (congrArg (fun a : Host (m:=m) (p:=p) => a.val) (e.trans f.symm))
    exact row_unique Z.selected_flat_nd b c um (eq.symm ▸ vm)
  have rowsDistinct : L.Nodup := by
    apply List.pairwise_filter.mpr
    have hd := (List.pairwise_flatten.mp Z.selected_flat_nd).2
    apply hd.imp
    intro B C dis b _ eq
    obtain ⟨u,hu,_⟩ := List.mem_map.mp (of_decide_eq_true b)
    exact dis u hu u (eq ▸ hu) rfl
  change (L.flatten.map (activeHost p)).length≤_
  rw [List.length_map]
  cases eq : L with
  | nil => simp
  | cons B rest =>
    have bm : B∈L := eq ▸ List.mem_cons_self
    have empty : rest=[] := List.eq_nil_iff_forall_not_mem.mpr (fun C cm => by
      have bEq := unique bm (eq ▸ List.mem_cons_of_mem _ cm)
      exact (List.nodup_cons.mp (eq ▸ rowsDistinct)).1 (bEq.symm ▸ cm))
    rw [empty]
    simpa using (Nat.le_of_eq (Z.row B (List.mem_filter.mp bm).1).len)

/-- Uniform root-first placement. The designated root can be either
the bin's primary host or an available donor for an unpaired extra. -/
theorem EarlyRun.place_rooted {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (anchor : Host (m:=m) (p:=p))
    (site : anchor∈primaryLabels F m p D ∨ anchor∈Z.dedicatedLabels)
    (T : Tree) (root : Fin T.order)
    (V : List (Fin T.order)) (nd : V.Nodup) (apart : root∉V)
    (banned : List (Host (m:=m) (p:=p))) (loss : Nat)
    (small : 2+V.length+banned.length+width n R+loss≤Z.dedicatedLabels.length)
    (lossCap : ∀ y, y=anchor ∨ y∈Z.dedicatedLabels → (debitTargets E y).length≤loss) :
    ∃ loc : PartialEmbedding T.graph (debitForest Z.hostGraph (Z.internalDebits++E))
        (root::orderedForest T root V),
      loc.image root=anchor ∧
      (∀ u∈V,loc.image u∈Z.dedicatedLabels ∧ loc.image u∉banned) ∧
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits
        (E++loc.payment (fun _ => true))) := by
  let H := debitForest Z.hostGraph (Z.internalDebits++E)
  let useable (y : Host (m:=m) (p:=p)) := y=anchor ∨ y∈Z.dedicatedLabels
  let lost (y : Host (m:=m) (p:=p)) := Z.internalPeers y++debitTargets E y
  let initial : PartialEmbedding T.graph H ([root]++[]) := {
    image := fun _ => anchor
    injectiveOn := fun h k _ => (List.mem_singleton.mp h).trans (List.mem_singleton.mp k).symm
    adjacent := fun h k e => False.elim (T.graph.adj_ne e
      ((List.mem_singleton.mp h).trans (List.mem_singleton.mp k).symm))
  }
  have cnt := (orderedForest_perm T root V).length_eq
  have orig : (root::orderedForest T root V).Nodup :=
    List.nodup_cons.mpr ⟨fun h => apart ((orderedForest_perm T root V).mem_iff.mp h),
      (orderedForest_perm T root V).nodup_iff.mpr nd⟩
  have capRoom : ∀ y,useable y→([root]++orderedForest T root V).length+banned.length+
        (lost y).length≤(forestNeighbors Z.hostGraph Z.dedicatedLabels y).length := by
    intro y hy
    have sep := Z.internal_peers_length y
    have cap := lossCap y hy
    have full : Z.dedicatedLabels.length≤(forestNeighbors Z.hostGraph Z.dedicatedLabels y).length+1 := by
      have h := maskForest_length (R:=Z.dedicatedLabels) (banned:=[y]) Z.dedicated_nodup
      have sub : maskForest Z.dedicatedLabels [y]⊆forestNeighbors Z.hostGraph Z.dedicatedLabels y := by
        intro z hz
        obtain ⟨inD,away⟩ := mem_maskForest.mp hz
        exact mem_forestNeighbors.mpr ⟨inD,Graph.adj_complete.mpr (fun e => away (List.mem_singleton.mpr e.symm))⟩
      have sh := (maskForest_nodup (banned:=[y]) Z.dedicated_nodup).length_le_of_subset sub
      simp only [List.length_singleton] at h
      omega
    simp only [List.singleton_append,List.length_cons,cnt,lost,List.length_append]
    omega
  have edgeAvailable : ∀ y,useable y→∀ z∈Z.dedicatedLabels,
        z∉lost y→Z.hostGraph.Adj y z→H.Adj y z := by
    intro y _ z _ ok adj
    apply debit_adj_of_fresh_name _ (Z.hostGraph.adj_ne adj)
    intro use
    rw [List.map_append,List.mem_append] at use
    rcases use with old|later
    · exact ok (List.mem_append_left _ (Z.internal_peer old))
    · exact ok (List.mem_append_right _ (incident_target later))
  obtain ⟨f,old,new⟩ := completeForestFromReserve T Z.hostGraph H root Z.dedicatedLabels banned
      lost useable [] [root] (orderedForest T root V) initial Z.dedicated_nodup
      (fun y h => .inr (mem_maskForest.mp h).1) (by simpa using orig)
      (by simpa using forest_append_anchor_order T root V) (by simp [cnt]; omega)
      (fun _ _ => .inl rfl) capRoom edgeAvailable (by simp) (by simp)
  let loc := f.relist (nextLive:=root::orderedForest T root V) (fun u => by simp)
  have atRoot : loc.image root=anchor := old root (by simp)
  have range (u : Fin T.order) (um : u∈V) :
      loc.image u∈Z.dedicatedLabels ∧ loc.image u∉banned :=
    new u ((orderedForest_perm T root V).mem_iff.mpr um)
  have foot : Z.EarlyFootprint (root::orderedForest T root V) loc.image := by
    have rest (u) (um : u∈root::orderedForest T root V) (ne : u≠root) :
        loc.image u∈Z.dedicatedLabels :=
      (range u ((orderedForest_perm T root V).mem_iff.mp ((List.mem_cons.mp um).resolve_left ne))).1
    rcases site with piv|donor
    · obtain ⟨a,ax,eq⟩ := List.mem_map.mp piv
      exact .partner a ax root (atRoot.trans eq.symm) rest
    · apply EarlyFootprint.dedicatedOnly
      intro u um
      by_cases eq : u=root
      · rw [eq,atRoot];exact donor
      exact rest u um eq
  exact ⟨loc,atRoot,range,⟨.add _ run T.graph _ loc (fun _ => true) foot⟩⟩
/-- Embed one actual active partner after earlier payments. Its
nonprimary sites go into the dedicated rows, avoiding the same-bin and
saturated-host bans. Physical losses are measured at the parent. -/
theorem EarlyRun.place_partner {E} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {a : Fin (m+1)} (ax : a∈excluded F m D) (T : Tree) (root : Fin T.order)
    (V : List (Fin T.order)) (nd : V.Nodup) (apart : root∉V)
    (banned : List (Host (m:=m) (p:=p))) (loss : Nat)
    (small : 2+V.length+banned.length+width n R+loss≤Z.dedicatedLabels.length)
    (lossCap : ∀ y, y=activeHost p a ∨ y∈Z.dedicatedLabels → (debitTargets E y).length≤loss) :
    ∃ loc : PartialEmbedding T.graph (debitForest Z.hostGraph (Z.internalDebits++E))
        (root::orderedForest T root V),
      loc.image root=activeHost p a ∧
      (∀ u∈V,loc.image u∈Z.dedicatedLabels ∧ loc.image u∉banned) ∧
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits
        (E++loc.payment (fun _ => true))) := by
  exact run.place_rooted Z (activeHost p a) (.inl (List.mem_map.mpr ⟨a,ax,rfl⟩))
    T root V nd apart banned loss small lossCap

end Regular.Layout
end BHPT.SmallCore
