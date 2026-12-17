module
public import BHPT.SmallCoreExceptionalArcs

@[expose] public section

/-! Real owner tickets are not depleted by ordinary payments.
An already begun head leaves at least one candidate whenever its
tail's remaining exceptional obligation is positive. -/
namespace BHPT.SmallCore.BlockEligibility.Internal.TicketRows
open SafePairs
variable {m b p : Nat} {G : BipartiteCopies m b p} (P : TicketRows G)

def spentExceptional (spent : List (Fin p)) (x : Fin b) : Nat :=
  ((bucket spent G.right x).filter (fun e => !P.ordinary e)).length

theorem exceptional_append (A B : List (Fin p)) (x : Fin b) :
    P.spentExceptional (A++B) x=P.spentExceptional A x+P.spentExceptional B x := by
  simp [spentExceptional,bucket,List.filter_append,List.length_append]

theorem left_owner_ticket (x : Fin b) (i : Fin m) (spent : List (Fin p)) (τ t : Rat)
    (stock : τ*t≤((P.candidates x i [] false).length:Rat))
    (used : (P.spentExceptional spent x:Rat)<τ*t) :
    0<(P.candidates x i spent false).length := by
  by_cases ok : 0<(P.candidates x i spent false).length
  · exact ok
  · have no : P.candidates x i spent false=[] := List.length_eq_zero_iff.mp (by omega)
    let A := P.candidates x i [] false
    let B := (bucket spent G.right x).filter (fun e => !P.ordinary e)
    have sub : A⊆B := by
      intro e em
      have h := (P.candidates_iff x i [] false e).mp em
      by_cases yep : e∈spent
      · exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨yep,decide_eq_true h.1⟩,by simp [h.2.2.2.1]⟩
      · have still := (P.candidates_iff x i spent false e).mpr ⟨h.1,h.2.1,yep,h.2.2.2⟩
        rw [no] at still
        exact False.elim (List.not_mem_nil still)
    have an : A.Nodup := (List.nodup_finRange _).filter _
    have bad := Rat.natCast_le_natCast.mpr (an.length_le_of_subset sub)
    change ((P.candidates x i [] false).length:Rat)≤(P.spentExceptional spent x:Rat) at bad
    grind

theorem all_live_owners (y : Fin b) (spent : List (Fin p)) (A : List (Fin b)) (I : List (Fin m))
    (τ t : Rat) (stock : ∀ x∈A,∀ i∈I,P.owner x i=true→τ*t≤((P.candidates x i [] false).length:Rat))
    (used : ∀ x∈A,(P.spentExceptional spent x:Rat)<τ*t) :
    ∀ x∈A,∀ i∈I,P.owner x i=true→(P.support y spent false x i↔P.permitted i y=true) := by
  intro x xm i im own
  constructor
  · exact fun h => h.1
  · intro yes
    exact ⟨yes,fun _ => own,P.left_owner_ticket x i spent τ t (stock x xm i im own) (used x xm)⟩

theorem exceptional_payment_from_room (y : Fin b) (spent : List (Fin p)) (A : List (Fin b)) (I : List (Fin m))
    (an : A.Nodup) (inod : I.Nodup) (τ t : Rat)
    (stock : ∀ x∈A,∀ i∈I,P.owner x i=true→τ*t≤((P.candidates x i [] false).length:Rat))
    (used : ∀ x∈A,(P.spentExceptional spent x:Rat)<τ*t)
    (expand : ∀ X : List (Fin b),X.Nodup→X⊆A→3*X.length≤
      (Hall.neighbors (fun x i => P.owner x i=true) X I).length)
    (blocked : ∀ x∈A,(I.filter (fun i => decide (P.owner x i=true ∧ ¬P.permitted i y=true))).length≤2) :
    Nonempty (P.RowPay y spent false A I) := by
  apply P.exceptional_payment y spent A I an inod expand
  intro x xm
  have sub : (I.filter (fun i => decide (P.owner x i=true ∧ ¬P.support y spent false x i)))⊆
      I.filter (fun i => decide (P.owner x i=true ∧ ¬P.permitted i y=true)) := by
    intro i im
    obtain ⟨yes,h⟩ := List.mem_filter.mp im
    obtain ⟨own,no⟩ := of_decide_eq_true h
    have not : ¬P.permitted i y=true := fun yesPermit =>
      no ((P.all_live_owners y spent A I τ t stock used x xm i yes own).mpr yesPermit)
    exact List.mem_filter.mpr ⟨yes,decide_eq_true ⟨own,not⟩⟩
  have nod : (I.filter (fun i => decide (P.owner x i=true ∧ ¬P.support y spent false x i))).Nodup :=
    inod.filter _
  exact Nat.le_trans (nod.length_le_of_subset sub) (blocked x xm)

theorem ordinary_all_guest (y : Fin b) (spent : List (Fin p)) (x : Fin b) (f : Fin m→Bool)
    (eligible : ∀ e,P.ordinary e=true→f (G.left e)=true) :
    rowMass ((List.finRange m).filter f) (P.available y spent true x)=
      rowMass (List.finRange m) (P.available y spent true x) := by
  rw [rowMass_filter]
  apply rowMass_congr
  intro i _
  cases flag : f i
  · have no : ¬P.support y spent true x i := by
      intro on
      obtain ⟨e,em⟩ := List.length_pos_iff_exists_mem.mp on.2.2
      have h := (P.candidates_iff x i spent true e).mp em
      have t := eligible e h.2.2.2.1
      rw [h.2.1,flag] at t
      contradiction
    rw [P.avail_blocked y spent true x i no]
    simp
  · rfl

theorem ordinary_on_subrow (H : Graph b) (y : Fin b) (spent : List (Fin p))
    (X : List (Fin b)) (nd : X.Nodup) (sub : X⊆incoming H y) (f : Fin m→Bool)
    (eligible : ∀ e,P.ordinary e=true→f (G.left e)=true) (t : Rat) (t0 : 0<t)
    (small : (b:Rat)≤(5:Rat)/100*t) (usedBound : ∀ x,(bucket spent G.right x).length≤b)
    (tailLoad : ∀ x∈X,(90:Rat)/100*t≤(P.near x).length)
    (blockedLoad : ∀ x∈X,((P.blocked x y).length:Rat)≤(10:Rat)/100*t)
    (cellLoad : ∀ i j,((P.guestCell i j).length:Rat)≤(49:Rat)/1000*t) :
    Nonempty (P.RowPay y spent true X ((List.finRange m).filter f)) := by
  have row (x : Fin b) (xm : x∈X) : (75:Rat)/100*t≤
      rowMass ((List.finRange m).filter f) (P.available y spent true x) := by
    rw [P.ordinary_all_guest y spent x f eligible,P.available_total x y spent]
    have h := Rat.natCast_le_natCast.mpr (P.live_loss x y spent)
    push_cast at h
    have lo := tailLoad x xm
    have up := blockedLoad x xm
    have count := Rat.natCast_le_natCast.mpr (usedBound x)
    grind
  have col (i : Fin m) (_ : i∈(List.finRange m).filter f) :
      rowMass X (fun x => P.available y spent true x i)≤(59:Rat)/100*t :=
    incoming_weight X y _ (fun x h => ((incoming_iff H y x).mp (sub h)).2) t (Rat.le_of_lt t0)
      (fun j => Rat.le_trans (P.stock_cell_bound X nd y i j spent) (cellLoad i j))
  exact P.ordinary_payment y spent X _ nd ((List.nodup_finRange _).filter _) t t0 row col

end BHPT.SmallCore.BlockEligibility.Internal.TicketRows
