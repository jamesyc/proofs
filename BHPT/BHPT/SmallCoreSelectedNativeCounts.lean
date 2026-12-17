module
public import BHPT.SmallCoreSelectedNativeFrames

@[expose] public section

/-! Exact transfer of all three exceptional-finish measurements.
The tolerances apply to literal native parent fans and the blocked
test uses the whole real placed image, including any paid auxiliary tips. -/
namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread MultiLeaf DiffuseOwner
variable {m w : Nat} {F : Family m} {H : Graph w}
    {Q : Frames F H} {label : Fin m→Fin w} (S : SelectedSites Q label)

private theorem index_list (L : List α) : (List.finRange L.length).map L.get=L := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private def ticketTail (t : OriginalAux F) : Fin m :=
  if h : t.2.1∈S.sites t.1 then S.address t.1 ⟨t.2.1,h⟩ else t.1

private def ticketBit (guestMask tailMask : Fin m→Bool) (t : OriginalAux F) :=
  guestMask t.1 && tailMask (ticketTail S t)

def SelectedSites.pendingCount (i : Fin m) (tailMask : Fin m→Bool) : Nat :=
  (((Q i).pending).filter fun t =>
    if h : (Q i).parent t∈S.sites i then tailMask (S.address i ⟨(Q i).parent t,h⟩) else false).length

def SelectedSites.weight (x i : Fin m) : Nat :=
  S.pendingCount i (fun z=>decide (z=x))

theorem SelectedSites.ticket_count (guestMask tailMask : Fin m→Bool) :
    ((allTickets (auxTape (live:=fun i=>(Q i).live) S.sites).length).filter
      (fun t=>guestMask (S.graph.left t) && tailMask (S.graph.right t))).length =
      mass (List.finRange m) (fun i => if guestMask i then S.pendingCount i tailMask else 0) := by
  let A := auxTape (live:=fun i=>(Q i).live) S.sites
  let bit := ticketBit S guestMask tailMask
  have enum := congrArg (fun (L : List (OriginalAux F))=>(L.filter bit).length) (index_list A)
  rw [List.filter_map,List.length_map] at enum
  have same : ∀ e : Fin A.length,bit (A.get e)=(guestMask (S.graph.left e) && tailMask (S.graph.right e)) := by
    intro e
    have center := (aux_at_spec (live:=fun i=>(Q i).live) S.sites e).1
    change (guestMask (A.get e).1 && tailMask (ticketTail S (A.get e)))=_
    unfold ticketTail
    rw [dite_eq_left center]
    rfl
  have one : ((allTickets A.length).filter (fun t=>guestMask (S.graph.left t) && tailMask (S.graph.right t))).length=
      (A.filter bit).length := by
    rw [←enum]
    exact congrArg List.length (List.filter_congr (fun e _=>(same e).symm))
  refine one.trans ((S.pending_tape_exact.filter bit).length_eq.trans ?_)
  unfold SelectedSites.pendingTape mass
  rw [List.filter_flatMap,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [List.filter_map,List.length_map,SelectedSites.selectedPending,List.filter_filter]
  unfold SelectedSites.pendingCount
  cases gp : guestMask i
  · simp [bit,ticketBit,gp]
  · rw [ite_eq_left (show true=true from rfl)]
    change ((Q i).pending.filter _).length=((Q i).pending.filter _).length
    apply congrArg List.length
    apply List.filter_congr
    intro u _
    by_cases h : (Q i).parent u∈S.sites i
    · simp [bit,ticketBit,ticketTail,gp,h]
    · simp [bit,ticketBit,ticketTail,gp,h]

private theorem sum_map_zero (L : List α) : (L.map (fun _=>0)).sum=0 := by
  induction L <;> simp_all

private theorem one_guest_mass {i : Fin m} {L : List (Fin m)} (nd : L.Nodup) (seen : i∈L)
    (f : Fin m→Nat) : mass L (fun j=>if j=i then f j else 0)=f i := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil seen)
  | cons j R ih =>
    have d := List.nodup_cons.mp nd
    change (if j=i then f j else 0) + mass R _=f i
    by_cases e : j=i
    · subst j
      have nilpay : R.map (fun j=>if j=i then f j else 0)=R.map (fun _=>0) := by
        apply List.map_congr_left
        intro j jm
        have off : j≠i := fun eq=>d.1 (eq ▸ jm)
        simp [off]
      unfold mass
      simp [nilpay,sum_map_zero]
    · simp only [ite_eq_right e,Nat.zero_add]
      exact ih d.2 ((List.mem_cons.mp seen).resolve_left (Ne.symm e))

theorem SelectedSites.ticket_weight (x i : Fin m) :
    ticketWeight (allTickets (auxTape (live:=fun i=>(Q i).live) S.sites).length) S.graph.right S.graph.left x i =
      S.weight x i := by
  have h := S.ticket_count (fun j=>decide (j=i)) (fun y=>decide (y=x))
  have nm := one_guest_mass (List.nodup_finRange _) (List.mem_finRange i) (S.weight x)
  simp only [decide_eq_true_eq] at h
  change _ = mass (List.finRange m) (fun j => if j=i then S.weight x j else 0) at h
  unfold ticketWeight
  apply Eq.trans _ (h.trans nm)
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  by_cases h : S.graph.left t=i <;> by_cases h' : S.graph.right t=x <;> simp [h,h']

theorem SelectedSites.tail_count (x : Fin m) :
    (atTail (allTickets (auxTape (live:=fun i=>(Q i).live) S.sites).length) S.graph.right x).length =
      mass (List.finRange m) (S.weight x) := by
  have h := S.ticket_count (fun _=>true) (fun y=>decide (y=x))
  simp only [Bool.true_and,ite_true] at h
  exact h

def frameBlocked (Q : Frames F H) (label : Fin m→Fin w) (y i : Fin m) : Bool :=
  decide (label y∈(Q i).live.map (Q i).placed.image)

theorem SelectedSites.blocked_tail_count (y x : Fin m) :
    ((atTail (allTickets (auxTape (live:=fun i=>(Q i).live) S.sites).length) S.graph.right x).filter
      (fun t=> !(permittedHead S.graph (fun i=>(Q i).placed) label t y))).length =
      mass (List.finRange m) (fun i => if frameBlocked Q label y i then S.weight x i else 0) := by
  have h := S.ticket_count (frameBlocked Q label y) (fun z=>decide (z=x))
  unfold atTail
  rw [List.filter_filter]
  apply Eq.trans _ h
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  unfold permittedHead frameBlocked
  by_cases h : label y∈(Q (S.graph.left t)).live.map (Q (S.graph.left t)).placed.image <;> simp [h]

/-- The only scalar inputs are the aggregate bounds on the exact
unpaid fans at the chosen original physical sites. -/
theorem SelectedSites.measured (cell : Fin m→Fin 3)
    (load : ∀ x,9800*m≤mass (List.finRange m) (S.weight x))
    (overlap : ∀ y x,x∈incoming cell y→
      mass (List.finRange m) (fun i=>if frameBlocked Q label y i then S.weight x i else 0)≤20*m)
    (two : ∀ y i,mass (incoming cell y) (fun x=>S.weight x i)≤6800*m) :
    MeasuredSelected S.graph (fun i=>(Q i).placed) label cell := by
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [S.tail_count]
    exact load x
  · intro y x h
    rw [S.blocked_tail_count]
    exact overlap y x h
  · intro y i
    simp only [S.ticket_weight]
    exact two y i

end BHPT.SmallCore.ExceptionalSelected
