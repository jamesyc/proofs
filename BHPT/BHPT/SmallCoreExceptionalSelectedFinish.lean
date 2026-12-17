module
public import BHPT.SmallCoreExceptionalSelectedOriginal

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread

variable {m c w : Nat} {G : BipartiteCopies m m c} {F : Family m} {A H : Graph w}
variable {live : (i : Fin m)→List (Fin (F i).order)}
variable {f : (i : Fin m)→PartialEmbedding (F i).graph H (live i)}
variable {label : Fin m→Fin w}

def permittedHead (G : BipartiteCopies m m c) (f : (i : Fin m)→PartialEmbedding (F i).graph H (live i))
    (label : Fin m→Fin w) (ticket : Fin c) (target : Fin m) : Bool :=
  decide (label target∉(live (G.left ticket)).map (f (G.left ticket)).image)

abbrev allTickets (c : Nat) := List.finRange c

/-- These are measured on actual placed original sites, not on an
independently resampled copy or an ideal placement. Repeated guests
are counted in the blocked load whenever the guest already meets y
at any original core, auxiliary, or otherwise resident vertex. -/
structure MeasuredSelected (G : BipartiteCopies m m c)
    (f : (i : Fin m)→PartialEmbedding (F i).graph H (live i))
    (label : Fin m→Fin w) (cell : Fin m→Fin 3) : Prop where
  massAt : ∀ x,9800*m≤(atTail (allTickets c) G.right x).length
  overlap : ∀ y x,x∈incoming cell y→
    ((atTail (allTickets c) G.right x).filter (fun t => !(permittedHead G f label t y))).length≤20*m
  twoCells : ∀ y i,mass (incoming cell y) (fun x => ticketWeight (allTickets c) G.right G.left x i)≤6800*m

theorem filtered_tail_eq {α η τ : Type} [DecidableEq α] (D : List τ) (tail : τ→α)
    (lane : τ→η→Bool) (x : α) (y : η) :
    atTail (permitted D lane y) tail x=(atTail D tail x).filter (fun t => lane t y) := by
  simp [atTail,permitted,List.filter_filter,Bool.and_comm]

theorem full_selected_finish (T : NativeTape (G:=G) f label) (cell : Fin m→Fin 3)
    (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)
    (m0 : 0<m) (P : MeasuredSelected G f label cell)
    (fresh : ∀ x y,x≠y→A.Adj (label x) (label y)) (ambient : A.edges⊆H.edges) :
    ∃ trace : List (Fin m×Fin c),∃ R : SelectedRun (allTickets c) G.right G.left (List.finRange m)
      (permittedHead G f label) (incoming cell) (List.finRange m)
      (empty_history (allTickets c) G.right) trace,
      (selectedDebit R label labelInj).Nodup ∧
      (∀ e,e∈selectedDebit R label labelInj↔e∈(cliqueZone ((List.finRange m).map label)).edges) ∧
      ∀ i : Fin m,
        ∃ u : PartialEmbedding (F i).graph H (live i++(requestList (out:=trace) T i).map (fun r => r.1.2)),
          (∀ x∈live i,u.image x=(f i).image x) ∧
          ∀ row : {r // r∈guestRows G trace i},u.image (T.source i (atGuest i row)).2=label row.val.1 := by
  let legal := permittedHead G f label
  have paid (y x : Fin m) (h : x∈incoming cell y) :
      9780*m≤(atTail (permitted (allTickets c) legal y) G.right x).length := by
    rw [filtered_tail_eq]
    have sum := Graph.length_filter_split (atTail (allTickets c) G.right x) (fun t => legal t y)
    have ov := P.overlap y x h
    have exact := P.massAt x
    change ((atTail (allTickets c) G.right x).filter (fun t => !legal t y)).length≤20*m at ov
    omega
  have cap (y i : Fin m) :
      mass (incoming cell y) (fun x =>
        ticketWeight (permitted (allTickets c) legal y) G.right G.left x i)≤6800*m := by
    have h : List.Sublist (permitted (allTickets c) legal y) (allTickets c) := List.filter_sublist
    exact Nat.le_trans (DegreeLedger.sum_map_le _ _ _ (fun x _ => (h.filter _).length_le)) (P.twoCells y i)
  obtain ⟨out,⟨rr⟩⟩ := run_selected (allTickets c) G.right G.left (List.finRange m) legal
    (incoming cell) (List.finRange m) m 0 m0 (by simp) (empty_history (allTickets c) G.right)
    (List.nodup_finRange _) (List.nodup_finRange _) (fun _ _ => (List.nodup_finRange _).filter _)
    (fun _ _ => List.mem_finRange _) (fun y _ => paid y) (fun y _ i _ => cap y i)
  refine ⟨out,rr,selected_debit_distinct rr label labelInj,selected_debit_exact rr label labelInj,?_⟩
  intro i
  obtain ⟨u,keep,put,_⟩ := selected_requests_paid rr T labelInj i
    (fun e h b => of_decide_eq_true b) fresh ambient
  exact ⟨u,keep,put⟩

end BHPT.SmallCore.ExceptionalSelected
