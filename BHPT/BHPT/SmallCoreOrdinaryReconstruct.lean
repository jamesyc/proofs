module
public import BHPT.SmallCoreOrdinaryNativeReplay

@[expose] public section

/-! Turn the ordinary chronological receipt into full embeddings
indexed by the same literal original guest IDs. When the ordinary
phase owns every ordinary edge, its accumulated named debit is
exactly the concatenation of full ordinary embedded tree edges. -/
namespace BHPT.SmallCore.OrdinaryReplay
open SlotJoin

variable {F : Family g} {K p : Nat}
variable {base : Graph w} {zone : List (Fin w)}
variable {row : Fin g→List (Edge w)}
variable {slots : ∀ i,OrdinarySlots (F i) K (row i).length}

def allOwned (i : Fin g) (_ : Edge (F i).order) : Bool := true

noncomputable def PaidGuest.full (P : PaidGuest base row slots) : Edge.Embedding (F P.i).order w :=
  P.embed.toFull (slots P.i).fills

theorem PaidGuest.every_payment (P : PaidGuest base row slots) :
    P.edges base row slots allOwned=(F P.i).graph.edges.map (Edge.map P.full) := by
  unfold PaidGuest.edges PartialEmbedding.payment
  let E := PartialEmbedding.ownedSource (F P.i).graph
    ((slots P.i).outside++vertices (slots P.i).slots) (allOwned P.i)
  have src : E=(F P.i).graph.edges := by
    unfold E PartialEmbedding.ownedSource Graph.induce
    rw [List.filter_filter]
    apply List.filter_eq_self.mpr
    intro e _
    exact Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ⟨(slots P.i).fills e.low,(slots P.i).fills e.high⟩⟩
  have mapped : E.attach.map (Edge.map P.full ∘ Subtype.val)=
      (F P.i).graph.edges.map (Edge.map P.full) := by
    rw [←List.map_map,List.attach_map_subtype_val,src]
  change E.attach.map _=_
  rw [←mapped]
  apply List.map_congr_left
  intro a _
  rfl

namespace State

variable (Q : State (p:=p) base zone row slots allOwned g)

theorem complete_order : Q.history.map PaidGuest.i=List.finRange g := by
  have history := Q.originalOrder
  simpa only [List.take_of_length_le (by simp : (List.finRange g).length≤g)] using history

theorem complete_size : Q.history.length=g := by
  have h := congrArg List.length Q.complete_order
  simpa only [List.length_map,List.length_finRange] using h

def readIndex (i : Fin g) : Fin Q.history.length := i.cast Q.complete_size.symm

theorem readIndex_correct (i : Fin g) : (Q.history.get (Q.readIndex i)).i=i := by
  have eq := Q.complete_order
  have h := congrArg (fun L : List (Fin g) => L[i.val]?) eq
  have fit : i.val<Q.history.length := (Q.readIndex i).isLt
  rw [List.getElem?_map,List.getElem?_eq_getElem fit,
    List.getElem?_eq_getElem (by simp),List.getElem_finRange] at h
  exact Option.some.inj h

noncomputable def fullFamily (i : Fin g) : Edge.Embedding (F i).order w :=
  Q.readIndex_correct i ▸ (Q.history.get (Q.readIndex i)).full

private theorem embedded_row (i : Fin g) :
    (F i).graph.edges.map (Edge.map (Q.fullFamily i))=
      (Q.history.get (Q.readIndex i)).edges base row slots allOwned := by
  have general (a : PaidGuest base row slots) (j : Fin g) (eq : a.i=j) :
      (F j).graph.edges.map (Edge.map (eq ▸ a.full))=a.edges base row slots allOwned := by
    subst j
    exact (a.every_payment).symm
  exact general (Q.history.get (Q.readIndex i)) i (Q.readIndex_correct i)

theorem exact_full_debit :
    ((List.finRange g).flatMap (fun i => (F i).graph.edges.map (Edge.map (Q.fullFamily i))))=
      Q.debit.spent.edges := by
  rw [←Q.bill]
  have enum : (List.finRange g).map (fun i => Q.history.get (Q.readIndex i))=Q.history := by
    apply List.ext_getElem
    · simp [Q.complete_size]
    · intro i hi hj
      simp [readIndex]
  have turn := congrArg (fun L : List (PaidGuest base row slots) =>
    L.flatMap (PaidGuest.edges base row slots allOwned)) enum
  rw [List.flatMap_map] at turn
  rw [←turn]
  rw [show (fun i => (F i).graph.edges.map (Edge.map (Q.fullFamily i)))=
    (PaidGuest.edges base row slots allOwned ∘ fun i => Q.history.get (Q.readIndex i)) from
    funext Q.embedded_row]
  rfl

theorem full_debit_disjoint :
    ((List.finRange g).flatMap (fun i => (F i).graph.edges.map (Edge.map (Q.fullFamily i)))).Nodup := by
  rw [Q.exact_full_debit]
  exact Q.debit.spent.nodup

end State
end BHPT.SmallCore.OrdinaryReplay
