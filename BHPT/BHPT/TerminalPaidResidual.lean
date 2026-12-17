module
public import BHPT.LeafResidualFrame
public import BHPT.TerminalProtectedJointStock
public import BHPT.TerminalExplicitFinish

@[expose] public section

namespace BHPT.AtomPrep
open Binary Coins Nibble TerminalMoments PinMerge
variable {v g j : Nat} {F : Family g} {S : Fin j→AtomTemplate v g} {L : OrdinaryVertexLayout F S}

/-- Actual paid atoms and actual prior source receipts, rather than
a graph chosen after the reserve tests, determine the residual. -/
def OrdinaryEdgeLayout.protected_residual (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S)
    (k : NativePort v g→Bool) (damage : List (Edge v)) (mask : Fin g→List (Fin v))
    (oldEdge : ∀ a∈E.prior,k (physicalPort a.paid)=false→a.paid∈damage)
    (newEdge : ∀ e∈P.choices.flatMap AtomChoice.edges,k (physicalPort e)=true)
    (oldSeat : ∀ i x,L.phase i x=.old→k (guestSlotPort i (L.before i x))=false→L.before i x∈mask i)
    (newSeat : ∀ a∈P.choices.flatMap AtomChoice.slots,k (guestSlotPort a.1 a.2)=true) :
    ProtectedSurvival k (Leaf.paidResidual (L.frame P)) (Leaf.unpaidSeats (L.frame P)) where
  old := damage
  masked := mask
  edge e openE notOld := by
    apply (Leaf.paid_residual_exact _ _).mpr
    intro paid
    obtain ⟨o,mo,eq⟩ := List.mem_map.mp paid
    have oMem := List.mem_filter.mp mo
    have h := Bool.and_eq_true_iff.mp oMem.2
    rcases E.sourceCovered o oMem.1 h.1 h.2 with ⟨a,ha,rfl⟩|⟨a,f,hf,rfl⟩
    · have same : a.paid=e := Subtype.ext ((a.paid_name P).symm.trans eq)
      exact notOld (same ▸ oldEdge a ha (same.symm ▸ openE))
    · have same : Edge.map (P.pick a).embedding f=e := Subtype.ext ((E.paid_name P a f).symm.trans eq)
      have pp := P.pick_mem a
      have paidEdge : Edge.map (P.pick a).embedding f∈P.choices.flatMap AtomChoice.edges :=
        List.mem_flatMap.mpr ⟨⟨a,P.pick a⟩,pp,List.mem_map.mpr ⟨f,hf,rfl⟩⟩
      have t := newEdge e (same ▸ paidEdge)
      rw [openE] at t
      cases t
  slot i y openS fresh := by
    apply decide_eq_true
    intro used
    obtain ⟨x,m,eq⟩ := List.mem_map.mp used
    have a := (List.mem_filter.mp m).2
    cases h : L.phase i x with
    | terminal =>
      change (L.phase i x).active=true at a
      rw [h] at a
      cases a
    | old =>
      have t := L.placed_old P h
      change L.placed P i x=y at eq
      rw [t] at eq
      exact fresh (eq ▸ oldSeat i x h (eq.symm ▸ openS))
    | ordinary b z =>
      have t := L.placed_ordinary P h
      change L.placed P i x=y at eq
      rw [t] at eq
      have s : ((S b).guest,(P.pick b).embedding.toFun (Fin.castAdd (S b).fixed z))∈
          AtomChoice.slots (Sigma.mk b (P.pick b)) :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨z,List.mem_finRange z,rfl⟩,rfl⟩
      have gi := L.ordinaryGuest _ _ _ _ h
      rw [gi,eq] at s
      have paidSlot : (i,y)∈P.choices.flatMap AtomChoice.slots :=
        List.mem_flatMap.mpr ⟨⟨b,P.pick b⟩,P.pick_mem b,s⟩
      have live := newSeat _ paidSlot
      rw [openS] at live
      cases live


/-- Given the measured first (J) row, the (I) table and the sparse
close cap, the measured same-tape protections and the original paid
templates produce the entire terminal input. Exact remaining edge
counts and guest compatibility are inferred here, not supplied. -/
theorem OrdinaryEdgeLayout.finish_from_paid_stock {n : Nat}
    {S : Fin j→AtomTemplate (hostOrder n) g} {L : OrdinaryVertexLayout F S}
    (E : OrdinaryEdgeLayout L) (P : PaidOrdinaryAtoms S)
    (sat : totalEdges F=hostBudget n) (guests : g≤2*hostOrder n)
    (J : TerminalDensities (hostOrder n) g) (leaf : Request (hostOrder n) g→Fin (hostOrder n)→Rat)
    (c κ p ε a τ : Rat) (c0 : 0<c) (c1 : c≤1) (κ0 : 0<κ) (p0 : 0<p) (p1 : p≤1)
    (large : (Leaf.terminalSchedule c κ c0 c1 κ0).cutoff≤hostOrder n)
    (v4 : 4≤hostOrder n) (small : ε≤p^3/8) (floor : c≤p^3/4)
    (a0 : 0≤a) (abb : a≤(Leaf.terminalSchedule c κ c0 c1 κ0).epsilon)
    (τ0 : 0≤τ) (τb : τ≤(Leaf.terminalSchedule c κ c0 c1 κ0).near)
    {keep : NativePort (hostOrder n) g→Bool} (H : ProtectedExtra p ε keep)
    (M : Fin g×Fin (hostOrder n)→Bool)
    (Q : ProtectedSurvival keep (Leaf.paidResidual (L.frame P)) (Leaf.reservedSeats (L.frame P) M))
    (D B : Nat) (edgeCap : ∀ x,(oldNeighbors Q.old x).length≤D) (slotCap : ∀ i,(Q.masked i).length≤B)
    (edgeDamage : (2:Rat)*(D:Rat)≤p^3/8*(hostOrder n:Rat))
    (bothDamage : (D:Rat)+2*(B:Rat)≤p^3/8*(hostOrder n:Rat))
    (ideal : IdealTerminalLaw (Leaf.requests (L.frame P)) J leaf c κ)
    (firstJ : ∀ t : EdgeTag (hostOrder n),t.1∈(Leaf.paidResidual (L.frame P)).edges→
      c*(hostOrder n:Rat)≤((guestsAt (Leaf.requests (L.frame P)) (Leaf.reservedSeats (L.frame P) M) t).length:Rat))
    (far : ∀ a,J.far a=J.far a.swap)
    (close : ∀ y,(closeStock (Leaf.paidResidual (L.frame P)) J y:Rat)≤τ*(hostOrder n:Rat))
    (I : TerminalITable (Leaf.paidResidual (L.frame P)) (Leaf.requests (L.frame P))
      (Leaf.reservedSeats (L.frame P) M) J (terminalCoefficientCap c) a) :
    Nonempty (Packing n F) := by
  let A := L.frame P
  let R := Leaf.paidResidual A
  let allow := Leaf.reservedSeats A M
  have nd := E.frame_edges_distinct P
  have le := E.frame_leaf_edges P
  have ⟨paths,masks⟩ := protected_actual_pair_stock p ε p0 p1 v4 small H R allow Q D B edgeCap slotCap edgeDamage bothDamage
  have gain := Rat.mul_le_mul_of_nonneg_right floor (Rat.natCast_nonneg (a:=hostOrder n))
  have counts : TerminalFrameCounts R (Leaf.requests A) allow J c τ :=
    ⟨Leaf.requests_nodup A,guests,Leaf.paid_residual_count A le nd sat,firstJ,
     fun y i j => Rat.le_trans gain (masks y i j),fun y z ne => Rat.le_trans gain (paths y z ne),far,close⟩
  exact Leaf.finish_from_terminal_tables_at_cutoff c κ c0 c1 κ0 n large A R allow J leaf a τ a0 abb τ0 τb
    ideal counts I (Leaf.reserved_seats_compatible A M) le nd (Leaf.paid_residual_disjoint A)

end BHPT.AtomPrep
