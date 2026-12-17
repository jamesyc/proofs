module
public import BHPT.SmallCoreExceptionalFrameCharges

@[expose] public section

namespace BHPT.SmallCore.Assisted
open MultiLeaf DiffuseOwner
variable {F : Fin w→Tree} {Q W : List (Fin w)} {q n b K d : Nat}
  {M : IterationParameters Q W q n b d}

namespace ClosedTransfers
variable {L : List (ClosedGuest F q K n b)} {r : Nat} {first : IterationStock M L r}
  {last : IterationStock M ([] : List (ClosedGuest F q K n b)) d}

noncomputable def newSiteCharge :
    {L : List (ClosedGuest F q K n b)} → {r : Nat} → {first : IterationStock M L r} →
    ClosedTransfers M first last→List (Fin w×Nat)
  | _,_,_,.finish _ => []
  | _,_,_,.more (g:=g) _ receipt _ _ _ later => newSiteCharge later++g.source.weightBill receipt.embedding

def ExactBook :
    {L : List (ClosedGuest F q K n b)} → {r : Nat} → {first : IterationStock M L r} →
    ClosedTransfers M first last→Prop
  | _,_,_,.finish _ => True
  | _,_,_,.more (g:=g) old receipt next _ _ later =>
      next.booked=old.booked++g.source.weightBill receipt.embedding ∧ later.ExactBook

theorem booked_eq (S : ClosedTransfers M first last) (actual : S.ExactBook) :
    last.booked.Perm (S.newSiteCharge++first.booked) := by
  induction S with
  | finish => simp [newSiteCharge]
  | @more g L r prior step next e last rest ih =>
    have h := ih actual.2
    rw [show next.booked=prior.booked++g.source.weightBill step.embedding from actual.1] at h
    refine h.trans ?_
    simp only [newSiteCharge,List.append_assoc]
    exact List.perm_append_comm.append_left _

private theorem row_mass_ge {α : Type} (A : List α) (w : α→Nat) (x : α) (xm : x∈A) :
    w x≤mass A w := by
  induction A with
  | nil => exact False.elim (List.not_mem_nil xm)
  | cons y L ih =>
    change w x≤w y+mass L w
    rcases List.mem_cons.mp xm with rfl|keep
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih keep) (Nat.le_add_left _ _)

theorem frameSites (S : ClosedTransfers M first last) (inside : pairHeads (roundArcs L)⊆Q) :
    ∀ a∈S.dates,a.2.frameSite (Q++W) := by
  induction S with
  | finish => simp [dates]
  | @more g rest r old receipt next status last later ih =>
    have left := inside (List.mem_cons_self : g.guards.1∈pairHeads (roundArcs (g::rest)))
    have right := inside (List.mem_cons_of_mem _ List.mem_cons_self : g.guards.2∈pairHeads (roundArcs (g::rest)))
    have nextIn : pairHeads (roundArcs rest)⊆Q := fun _ h => inside
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    intro a am u um
    rcases List.mem_cons.mp am with rfl|am
    · change u∈finalLive g.source.fixed g.source.steps++receipt.extra at um
      change receipt.extended.image u∈Q++W
      rcases List.mem_append.mp um with core|extra
      · rw [receipt.keeps u core]
        rcases g.source.center_or_donor u core with e|e|e|e
        · subst u
          exact List.mem_append_left _ (receipt.guardLeft.symm ▸ left)
        · subst u
          exact List.mem_append_left _ (receipt.guardRight.symm ▸ right)
        · exact List.mem_append_left _ (receipt.centerLocations u e)
        · exact List.mem_append_right _ (receipt.donorLocations u e)
      have originalExtra : u∈receipt.original.rows.map (fun a => a.1.2) :=
        receipt.original.extraExact ▸ extra
      obtain ⟨ticket, tm, eq⟩ := List.mem_map.mp originalExtra
      rw [←eq,receipt.original.host ticket tm]
      have to : (receipt.embedding.image ticket.1.1,ticket.2)∈receipt.added := by
        rw [receipt.original.orientation]
        exact List.mem_map_of_mem tm
      have there : (receipt.embedding.image ticket.1.1,ticket.2)∈receipt.next.star :=
        receipt.addStar.symm ▸ List.mem_append_right _ to
      have paid := paid_arc receipt.next.noLoops there
      have phys := receipt.next.physical.physical (receipt.next.exactPaid.symm ▸ paid)
      have inside := clique_iff_onPanel.mp phys
      exact List.mem_append_left _ (by
        unfold Edge.ofDistinct at inside
        split at inside
        · exact inside.2
        · exact inside.1)
    exact ih nextIn a am u um

end ClosedTransfers
end BHPT.SmallCore.Assisted
