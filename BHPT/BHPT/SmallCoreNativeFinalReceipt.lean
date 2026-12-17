module
public import BHPT.SmallCoreNativeLowJoin
public import BHPT.SmallCoreNamedJoin
public import BHPT.SmallCoreNativeInternalFence
public import BHPT.SmallCoreDonorBatchJoin

@[expose] public section

/-! Recover the input packing once the genuine remaining non-ordinary
guests have been settled. No regular block certificate, external invoice
balance or partition of the host edges is part of the late handoff. -/
namespace BHPT.SmallCore.Regular.Layout.NativeLowPhases
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {H : Graph (m+1+p)} {B : PhysicalOrdinaryInput U H}
  {cut giantThreshold ordinaryThreshold : Nat} {E : List (Edge (m+1+p))}
  {zone : List (Fin (m+1+p))}
  (A : Z.NativeLowPhases C B cut giantThreshold ordinaryThreshold E zone)

theorem paid_nodup : A.paid.Nodup := by
  refine List.nodup_append.mpr ⟨A.giants.settled.unique,A.ordinary.debit.spent.nodup,?_⟩
  intro a ha d hd eq
  exact (mem_debitForest.mp (OrdinaryPolicy.mem_policy.mp
    (A.ordinary.debit.physical hd)).1).2 (eq ▸ ha)

theorem ordinary_bill :
    NamedRoster U.ordinary (List.finRange U.ordinaryCount)
      (A.ordinary.debit.spent.edges.map Subtype.val) := by
  exact NamedRoster.from_edges (OrdinaryReplay.State.fullFamily A.ordinary) _
    (OrdinaryReplay.State.exact_full_debit A.ordinary)

theorem paid_safe : Z.CrossDebitSafe C A.paid :=
  Z.cross_safe_joins C A.giants.settled.safe (Z.cross_safe_of_policy C A.ordinary.debit.physical)

variable (r : RosterSource (sort_family U.regular) G)

structure LateReceipt where
  later : List (Edge (m+1+p))
  contact : ∀ d∈later,d.low∈Z.fringeLabels ∨ d.high∈Z.fringeLabels
  unique : (A.paid++later).Nodup
  complete : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→
    Orientation.name (x,y)∈(A.paid++later).map Subtype.val
  restored : NamedRoster (sort_family U.regular) (Z.remaining r)
    ((A.giants.settled.ledger++later).map Subtype.val)

theorem total_from_receipts (late : A.LateReceipt r) (host : m+1+p=2*n+1) :
    (A.paid++late.later).length+
      Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
        (Edge.complete (m+1+p)).length := by
  have reg := late.restored.pay_length
  have ord := A.ordinary_bill.whole_length
  have all := Z.remaining_mass r
  rw [sort_total_edges] at all
  have full := U.ledger.full
  rw [List.length_map,List.length_append] at reg
  rw [List.length_map] at ord
  have cap : (Edge.complete (m+1+p)).length=(2*n+1)*n := by rw [host,complete_odd_count]
  rw [cap,List.length_append,paid,List.length_append]
  omega

private theorem replay_order (L O T : List (Edge w)) (R : List (Orientation.Arc w)) :
    (((L++T).map Subtype.val++R)++O.map Subtype.val).Perm (((L++O++T).map Subtype.val)++R) := by
  have h := (List.perm_append_comm (l₁:=T.map Subtype.val++R)
    (l₂:=O.map Subtype.val)).append_left (L.map Subtype.val)
  simp only [List.map_append,List.append_assoc] at h ⊢
  exact h

set_option maxHeartbeats 1300000 in
theorem packing_of_receipt {ν : Rat} (late : A.LateReceipt r)
    (data : Z.TerminalCoarse ν ((giantThreshold+cut)+(ordinaryThreshold+cut)))
    (scale : Scale n R δ) (accepted : Accepted G n R (kept (sort_family U.regular) m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1) (host : m+1+p=2*n+1) :
    Nonempty (Packing n F) := by
  have prior := A.prior_from_actual_low_phases late.later
    (Z.no_regular_cross_from_fringe _ late.contact)
    (Z.physical_no_repeat C late.unique (Z.cross_safe_joins C A.paid_safe (Z.cross_safe_fringe C late.contact)))
    (A.total_from_receipts r late host) late.complete
  obtain ⟨f,_,paid⟩ := Z.terminal_complete_of_original_prior C data scale accepted thin cheap prior
  have placed := (Z.regular_join r late.restored f).append_families A.ordinary_bill
  have full := placed.permute .rfl ((replay_order _ _ _ _).trans paid)
  obtain ⟨P⟩ := full.to_packing host (List.pairwise_map.mpr
    ((Edge.complete_nodup _).imp (fun ne eq => ne (Subtype.ext eq))))
  exact ⟨U.sorted_restore.restore P⟩

end BHPT.SmallCore.Regular.Layout.NativeLowPhases
