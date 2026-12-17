module
public import BHPT.SmallCoreExceptionalFrameCharges
public import BHPT.SmallCoreExceptionalWorldCharges

@[expose] public section

namespace BHPT.SmallCore.MultiLeaf
open Assisted
variable {T : Tree} {H : Graph w} (A : Frame T H)

private theorem core_endpoint_edge (e : Edge T.order) (em : e∈T.graph.edges)
    (lo : e.low∈T.coreLabels) (hi : e.high∈T.coreLabels) : e∈T.coreGraph.edges :=
  (T.graph.mem_induce _ _).mpr ⟨em,lo,hi⟩

/-- Only core edges debit the donor palette once all previously paid
ordinary leaf edges have both endpoints on their actual panels. The
source condition is checked on the same embedding and original
edge indices, not on a projected placed host. -/
theorem Frame.physical_donor_total (W : List (Fin w))
    (fenced : ∀ s : {e // e∈PartialEmbedding.ownedSource T.graph A.live (fun _ => true)},
      ((A.placed.transport s).low∈W ∨ (A.placed.transport s).high∈W) →
        s.val.low∈T.coreLabels ∧ s.val.high∈T.coreLabels) :
    mass (A.placed.payment (fun _ => true)) (qCost W)≤2*T.coreGraph.edges.length := by
  let L := PartialEmbedding.ownedSource T.graph A.live (fun _ => true)
  let hit (s : {e // e∈L}) := decide ((A.placed.transport s).low∈W ∨ (A.placed.transport s).high∈W)
  let charged := L.attach.filter hit
  have cp : charged.length≤T.coreGraph.edges.length := by
    have nd : L.Nodup := (T.graph.induce _).nodup.filter _
    have rows : (charged.map Subtype.val).Nodup := by
      have sub : charged.Sublist L.attach := List.filter_sublist
      have exact := sub.map Subtype.val
      rw [List.attach_map_subtype_val] at exact
      exact nd.sublist exact
    have sub : charged.map Subtype.val⊆T.coreGraph.edges := by
      intro e h
      obtain ⟨s,sm,rfl⟩ := List.mem_map.mp h
      have t := fenced s (of_decide_eq_true (List.mem_filter.mp sm).2)
      exact core_endpoint_edge s.val (PartialEmbedding.mem_ownedSource.mp s.property).1 t.1 t.2
    exact List.length_map _ ▸ rows.length_le_of_subset sub
  let charge (s : {e // e∈L}) := qCost W (A.placed.transport s)
  have forces (s : {e // e∈L}) :
      charge s≤if hit s then 2 else 0 := by
    unfold charge hit qCost
    by_cases x : (A.placed.transport s).low∈W <;>
      by_cases y : (A.placed.transport s).high∈W <;> simp [x,y]
  have all := DegreeLedger.sum_map_le L.attach charge (fun s => if hit s then 2 else 0) (fun s _ => forces s)
  change mass L.attach charge≤mass L.attach (fun s => if hit s then 2 else 0) at all
  have eq : mass charged (fun _=>2)=mass L.attach (fun s => if hit s then 2 else 0) :=
    DegreeLedger.sum_filter_as_weight L.attach hit (fun _=>2)
  rw [←eq,mass_const] at all
  unfold PartialEmbedding.payment mass
  rw [List.map_map]
  exact Nat.le_trans all (Nat.mul_le_mul_left _ cp)

end BHPT.SmallCore.MultiLeaf
