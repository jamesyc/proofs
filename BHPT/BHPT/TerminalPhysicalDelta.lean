module
public import BHPT.TerminalTailRepair
public import BHPT.AtomNativeNonterminal

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge
variable {v g c : Nat}

/-- Once the row degree is known, the one-sided paint damage
pays for *both* directions of the final physical row change. -/
private theorem two_set_count (L : List α) (r s : α→Bool) :
    (L.filter (fun x => r x != s x)).length+(L.filter s).length =
      (L.filter r).length+2*(L.filter (fun x => s x && !r x)).length := by
  induction L with
  | nil => rfl
  | cons z Z h =>
    cases a : r z <;> cases b : s z <;> simp [a,b] <;> omega

noncomputable def hostNeighbors (G : Graph v) (y : Fin v) : List (Fin v) := by
  classical exact (List.finRange v).filter (fun z => decide (G.Adj y z))

theorem host_neighbors_degree (G : Graph v) (y : Fin v) : (hostNeighbors G y).length=G.degree y := by
  let B := (incidentTags G y).map (fun t => t.arc.2)
  have nd : (hostNeighbors G y).Nodup := (List.nodup_finRange _).filter _
  have e := (List.perm_ext_iff_of_nodup nd (incident_tip_nodup G y)).mpr (by
    intro x
    simp only [hostNeighbors,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    exact ⟨fun a => by
      obtain ⟨t,m,h⟩ := neighbor_tag_exact.mp a
      exact List.mem_map.mpr ⟨t,m,h⟩,fun h => by
      obtain ⟨t,m,n⟩ := List.mem_map.mp h
      exact neighbor_tag_exact.mpr ⟨t,m,n⟩⟩)
  have b := e.length_eq
  simp only [List.length_map,incidentTags] at b
  exact b.trans (by
    unfold Graph.degree
    congr 1
    apply List.filter_congr
    intro a _
    by_cases h : a.low=y ∨ a.high=y
    · have k : y=a.low ∨ y=a.high := h.imp Eq.symm Eq.symm
      rw [decide_eq_true h,decide_eq_true k]
    · have k : ¬(y=a.low ∨ y=a.high) := fun k=>h (k.imp Eq.symm Eq.symm)
      rw [decide_eq_false h,decide_eq_false k])

noncomputable def lostPaint (R G : Graph v) (y : Fin v) : List (Fin v) := by
  classical exact (List.finRange v).filter (fun z=>decide (G.Adj y z ∧ ¬R.Adj y z))

theorem physical_delta_exact (R G : Graph v) (y : Fin v) :
    (changedNeighbors R G y).length+G.degree y=R.degree y+2*(lostPaint R G y).length := by
  classical
  let a x := decide (R.Adj y x)
  let b x := decide (G.Adj y x)
  have c := two_set_count (List.finRange v) a b
  have sym : (fun z => a z != b z)=(fun z => decide (¬(R.Adj y z↔G.Adj y z))) := by
    funext z
    by_cases r : R.Adj y z <;> by_cases g : G.Adj y z <;> simp [a,b,r,g]
  have lost : (fun z => b z && !a z)=(fun z => decide (G.Adj y z ∧ ¬R.Adj y z)) := by
    funext z
    by_cases r : R.Adj y z <;> by_cases g : G.Adj y z <;> simp [a,b,r,g]
  rw [sym,lost] at c
  change (changedNeighbors R G y).length + (hostNeighbors G y).length =
    (hostNeighbors R y).length+2*(lostPaint R G y).length at c
  simpa only [host_neighbors_degree] using c

theorem raw_terminal_loss (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : Fin c) (real : ∀ u,(P.stock u).terminal=a) (R : Graph v) (M : Fin g×Fin v→Bool)
    (H : ProtectedSurvival (notTerminal P.stock st σ) R M) (y : Fin v) :
    (lostPaint R (rawTerminalGraph P st σ a) y).length≤(oldNeighbors H.old y).length := by
  classical
  let W := lostPaint R (rawTerminalGraph P st σ a) y
  apply List.Nodup.length_le_of_subset (l₁:=W) ((List.nodup_finRange _).filter _)
  intro z m
  obtain ⟨paint,absent⟩ := of_decide_eq_true (List.mem_filter.mp m).2
  have ne := Graph.adj_ne paint
  let e := Edge.ofDistinct y z ne
  have seen := (raw_terminal_adj P st σ a ne).mp paint
  have f : notTerminal P.stock st σ (physicalPort e)=false := by
    apply (not_terminal_false ..).mpr
    rw [real]
    exact seen
  by_cases used : e∈H.old
  · exact old_neighbors_cover H.old y z ne used
  · exact False.elim (absent (physical_address_adj R y z ne (H.edge e f used)))

theorem raw_terminal_symmetric_change (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : Fin c) (real : ∀ u,(P.stock u).terminal=a) (R : Graph v) (M : Fin g×Fin v→Bool)
    (H : ProtectedSurvival (notTerminal P.stock st σ) R M) (S D : Nat)
    (y : Fin v)
    (upper : R.degree y≤(rawTerminalGraph P st σ a).degree y+S)
    (old : (oldNeighbors H.old y).length≤D) :
    (changedNeighbors R (rawTerminalGraph P st σ a) y).length≤S+2*D := by
  have e := physical_delta_exact R (rawTerminalGraph P st σ a) y
  have l := Nat.le_trans (raw_terminal_loss P st σ a real R M H y) old
  omega

theorem raw_terminal_slot_agree {F : Family g} (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : Fin c) (real : ∀ u,(P.stock u).terminal=a) (L : Leaf.Frames F v)
    (H : ProtectedSurvival (notTerminal P.stock st σ) (Leaf.paidResidual L) (Leaf.unpaidSeats L))
    (i : Fin g) (z : Fin v) (outside : z∉H.masked i) :
    Leaf.reservedSeats L (rawTerminalSlots P st σ a) (i,z)=rawTerminalSlots P st σ a (i,z) := by
  unfold Leaf.reservedSeats
  cases p : rawTerminalSlots P st σ a (i,z)
  · rfl
  · have h : notTerminal P.stock st σ (guestSlotPort i z)=false := by
      apply (not_terminal_false ..).mpr
      rw [real]
      exact of_decide_eq_true p
    have keep := H.slot i z h outside
    rw [keep]
    rfl

end BHPT.TerminalMoments
