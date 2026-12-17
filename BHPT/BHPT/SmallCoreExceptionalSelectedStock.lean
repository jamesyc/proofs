module
public import BHPT.SmallCoreExceptionalSelectedHall

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

variable {α β τ η : Type} [DecidableEq α] [DecidableEq β] [DecidableEq τ]

def atTail (tape : List τ) (tail : τ→α) (x : α) : List τ :=
  tape.filter (fun t => decide (tail t=x))

def permitted (tape : List τ) (legal : τ→η→Bool) (head : η) : List τ :=
  tape.filter (fun t => legal t head)

omit [DecidableEq τ] in
theorem at_tail (tape : List τ) (tail : τ→α) (x : α) {t : τ} :
    t∈atTail tape tail x ↔ t∈tape ∧ tail t=x := by simp [atTail]

omit [DecidableEq τ] in
theorem tail_tally (tape : List τ) (guest : τ→β) (tail : τ→α) (x : α) (gs : List β)
    (nd : gs.Nodup) (covers : ∀ e∈tape,guest e∈gs) :
    mass gs (ticketWeight tape tail guest x)=(atTail tape tail x).length := by
  have c : ∀ z, ticketWeight tape tail guest x z=(bucket (atTail tape tail x) guest z).length := by
    intro z
    simp [ticketWeight,atTail,bucket,List.filter_filter,Bool.and_comm]
  have h := mass_bucket gs nd (atTail tape tail x) guest
  have keep : (atTail tape tail x).filter (fun e => decide (guest e∈gs))=atTail tape tail x :=
    List.filter_eq_self.mpr (fun e m => decide_eq_true (covers e ((at_tail tape tail x).mp m).1))
  rw [keep] at h
  rw [show (ticketWeight tape tail guest x)=(fun z => (bucket (atTail tape tail x) guest z).length) from funext c]
  exact h

/-- The number of removed copies from a given literal tail is no
larger than the actual history's tail count, regardless of which
guest IDs or leaf ordinals those earlier payments used. -/
theorem tail_after_spends (L spent : List τ) (tail : τ→α) (x : α) (nd : L.Nodup) :
    (atTail L tail x).length≤
      (atTail (Hall.without L spent) tail x).length+(atTail spent tail x).length := by
  let a := atTail L tail x
  let b := atTail (Hall.without L spent) tail x
  let c := a.filter (fun t => decide (t∈spent))
  have br : b=a.filter (fun t => !decide (t∈spent)) := by
    simp [a,b,atTail,Hall.without,List.filter_filter,Bool.and_comm]
  have dec := Graph.length_filter_split a (fun t => decide (t∈spent))
  rw [←br] at dec
  have hn : c.Nodup := (nd.filter _).filter _
  have sub : c⊆atTail spent tail x := by
    intro t h
    have e := List.mem_filter.mp h
    exact (at_tail spent tail x).mpr ⟨of_decide_eq_true e.2,((at_tail L tail x).mp e.1).2⟩
  have cap := hn.length_le_of_subset sub
  change c.length+b.length=a.length at dec
  change a.length≤b.length+_ ; omega

theorem before_to_after {L spent : List τ} (tail : τ→α) (guest : τ→β)
    (x : α) (i : β) :
    ticketWeight (Hall.without L spent) tail guest x i≤ticketWeight L tail guest x i := by
  have h : List.Sublist (Hall.without L spent) L := List.filter_sublist
  exact (h.filter _).length_le

structure SelectedHistory (tape : List τ) (tail : τ→α) (r : Nat) where
  spent : List τ
  distinct : spent.Nodup
  genuine : spent⊆tape
  perTail : ∀ x,(atTail spent tail x).length≤r

def empty_history (tape : List τ) (tail : τ→α) : SelectedHistory tape tail 0 :=
  ⟨[],List.nodup_nil,by simp,by simp [atTail]⟩

/-- Apply the actual Mixed §4 margin after subtracting previous genuine
payments. The resulting new history maintains the one-tip-per-tail
increment and cannot claim any already-used original tip. -/
theorem selected_step (tape : List τ) (tail : τ→α) (guest : τ→β)
    (gs : List β) (legal : τ→η→Bool) (tails : List α) (head : η)
    (m r : Nat) (m0 : 0<m) (early : r≤m)
    (T : SelectedHistory tape tail r) (nd : tape.Nodup) (gn : gs.Nodup) (tn : tails.Nodup)
    (covers : ∀ e∈tape,guest e∈gs)
    (low : ∀ x∈tails,9780*m≤(atTail (permitted tape legal head) tail x).length)
    (hi : ∀ i∈gs,mass tails (fun x => ticketWeight (permitted tape legal head) tail guest x i)≤6800*m) :
    ∃ B : IncomingBooking tails gs (Hall.without (permitted tape legal head) T.spent) tail guest,
      ∃ next : SelectedHistory tape tail (r+1),
        next.spent=T.spent++tails.attach.map B.atTail ∧
        (∀ t∈tails.attach.map B.atTail,legal t head=true) := by
  let A := permitted tape legal head
  let C := Hall.without A T.spent
  have aND : A.Nodup := nd.filter _
  have back : C⊆tape := fun _ h => (List.mem_filter.mp (Hall.mem_without.mp h).1).1
  have bound (x : α) (xm : x∈tails) : 6800*m≤mass gs (ticketWeight C tail guest x) := by
    rw [tail_tally C guest tail x gs gn (fun e em => covers e (back em))]
    have bill := tail_after_spends A T.spent tail x aND
    change (atTail A tail x).length≤(atTail C tail x).length+(atTail T.spent tail x).length at bill
    have b := T.perTail x
    have l := low x xm
    change 9780*m≤(atTail A tail x).length at l
    omega
  obtain ⟨B⟩ := book_incoming tails gs C tail guest tn gn (6800*m) (by omega) bound
    (fun i im => Nat.le_trans (DegreeLedger.sum_map_le _ _ _
      (fun x _ => before_to_after tail guest x i)) (hi i im))
  let R := tails.attach.map B.atTail
  have stands : ∀ e∈R,e∈C := by
    intro e h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact (B.literal x).1
  have ndR : R.Nodup := by
    have dn : tails.attach.Nodup := by
      have d : (tails.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
      exact List.Pairwise.of_map Subtype.val (fun _ _ no eq => no (congrArg Subtype.val eq)) d
    exact List.Pairwise.map _ (fun x y no eq => no (B.distinctGuest (congrArg guest eq))) dn
  have liveR (x : α) : (atTail R tail x).length≤1 := by
    apply Nat.le_of_not_gt
    intro large
    have pos : 0<(atTail R tail x).length := by omega
    obtain ⟨t,hit⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    have short : atTail R tail x⊆[t] := by
      intro s hs
      obtain ⟨u,_,he⟩ := List.mem_map.mp ((at_tail R tail x).mp hit).1
      obtain ⟨v,_,se⟩ := List.mem_map.mp ((at_tail R tail x).mp hs).1
      have ut := (B.literal u).2.1
      have vt := (B.literal v).2.1
      have eq : u=v := Subtype.ext (ut.symm.trans ((congrArg tail he).trans
        (((at_tail R tail x).mp hit).2.trans (((at_tail R tail x).mp hs).2.symm.trans
          ((congrArg tail se).symm.trans vt)))))
      exact List.mem_singleton.mpr (se.symm.trans (eq.symm ▸ he))
    have dn : (atTail R tail x).Nodup := ndR.filter _
    have nb := dn.length_le_of_subset short
    simp at nb
    omega
  refine ⟨B,⟨T.spent++R,?_,?_,?_⟩,rfl,?_⟩
  · refine List.nodup_append.mpr ⟨T.distinct,ndR,?_⟩
    intro e eOld s sNew eq
    exact (Hall.mem_without.mp (stands _ sNew)).2 (eq ▸ eOld)
  · intro e em
    exact (List.mem_append.mp em).elim (fun h => T.genuine h) (fun h => back (stands _ h))
  · intro x
    have h := T.perTail x
    have k := liveR x
    simp only [atTail,List.filter_append,List.length_append] at *
    omega
  · intro e em
    exact (List.mem_filter.mp (Hall.mem_without.mp (stands _ em)).1).2

end BHPT.SmallCore.ExceptionalSelected
