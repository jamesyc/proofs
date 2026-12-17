module
public import BHPT.TerminalNativeLocalPayment
public import BHPT.AtomDecompMpay

@[expose] public section

/-! Restore the real installed permissions on *the already selected*
provisional atoms. Only the actual originally positive ordinary or
backup witnesses are used. Embeddings, slots, edges, and order are
retained verbatim. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PinMerge

variable {v g j c : Nat} {S : Fin j→AtomTemplate v g} {P : BulkPaint v g c}
variable (A B : BulkProgram (fun a=>beforeActivation (S a)) P) (st : BulkStatus v g) (σ : BulkTape v g c)

namespace PaidOrdinaryAtoms

def activate_one
    (ordinary : ∀ a,((A.menu a).installPermissions (S a)).LocalAdmitted st σ)
    (reserve : ∀ a,((B.menu a).installPermissions (S a)).LocalAdmitted st σ)
    (t : AtomChoice (fun a=>beforeActivation (S a)))
    (uses : t∈A.live st σ ∨ t∈B.live st σ) : AtomChoice S :=
  let h : (∀ x,(S t.1).slotOK (t.2.atFree x)=true) ∧
      ∀ e∈(S t.1).graph.edges,(S t.1).edgeOK (Edge.map t.2.embedding e)=true :=
    uses.elim
      (fun m=>ordinary t.1 t.2 (A.live_pos st σ m))
      (fun m=>reserve t.1 t.2 (B.live_pos st σ m))
  ⟨t.1,⟨t.2.embedding,t.2.attends,h.1,h.2⟩⟩

variable (Q : PaidOrdinaryAtoms (fun a=>beforeActivation (S a)))
variable (ordinary : ∀ a,((A.menu a).installPermissions (S a)).LocalAdmitted st σ)
    (reserve : ∀ a,((B.menu a).installPermissions (S a)).LocalAdmitted st σ)
    (uses : ∀ t∈Q.choices,t∈A.live st σ ∨ t∈B.live st σ)

def activate_choices : List (AtomChoice S) :=
  Q.choices.attach.map (fun t=>activate_one A B st σ ordinary reserve t.1 (uses t.1 t.2))

theorem activation_slots_exact :
    (activate_choices A B st σ Q ordinary reserve uses).flatMap AtomChoice.slots=
      Q.choices.flatMap AtomChoice.slots := by
  unfold activate_choices
  calc
    _ = (Q.choices.attach.map Subtype.val).flatMap AtomChoice.slots := by
      rw [List.flatMap_map,List.flatMap_map]
      rfl
    _ = _ := by rw [List.attach_map_subtype_val]

theorem activation_edges_exact :
    (activate_choices A B st σ Q ordinary reserve uses).flatMap AtomChoice.edges=
      Q.choices.flatMap AtomChoice.edges := by
  unfold activate_choices
  calc
    _ = (Q.choices.attach.map Subtype.val).flatMap AtomChoice.edges := by
      rw [List.flatMap_map,List.flatMap_map]
      rfl
    _ = _ := by rw [List.attach_map_subtype_val]

noncomputable def activate_scoped : PaidOrdinaryAtoms S where
  choices := activate_choices A B st σ Q ordinary reserve uses
  allJobs := by
    unfold activate_choices
    have eq : (Q.choices.attach.map
        (fun t=>activate_one A B st σ ordinary reserve t.val (uses t.val t.property))).map Sigma.fst =
        Q.choices.map Sigma.fst := by
      rw [List.map_map]
      change Q.choices.attach.map (fun t=>t.val.1)=Q.choices.map Sigma.fst
      exact List.attach_map_val
    rw [eq]
    exact Q.allJobs
  edgesDistinct := (activation_edges_exact A B st σ Q ordinary reserve uses).symm ▸ Q.edgesDistinct
  slotsDistinct := (activation_slots_exact A B st σ Q ordinary reserve uses).symm ▸ Q.slotsDistinct

theorem activation_pick_exact (a : Fin j) (x : Fin (S a).free) :
    ((activate_scoped A B st σ Q ordinary reserve uses).pick a).atFree x=(Q.pick a).atFree x := by
  let t : {q // q∈Q.choices} := ⟨⟨a,Q.pick a⟩,Q.pick_mem a⟩
  have h : activate_one A B st σ ordinary reserve t.1 (uses t.1 t.2)∈
      (activate_scoped A B st σ Q ordinary reserve uses).choices :=
    List.mem_map.mpr ⟨t,List.mem_attach _ t,rfl⟩
  have j := (activate_scoped A B st σ Q ordinary reserve uses).pick_eq a _ h
  rw [←j]
  rfl

end PaidOrdinaryAtoms
end BHPT.AtomPrep
