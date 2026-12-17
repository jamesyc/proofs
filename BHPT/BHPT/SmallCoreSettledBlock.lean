module
public import BHPT.SmallCoreHeavyPaidBlock
public import BHPT.SmallCoreDiffuseBlockLemma

@[expose] public section

/-! End of the within-block construction. This interface is common
to all concentrated or diffuse homogeneous families. The physical
partition, the remaining guest/host degrees and the matching reserve
refer to the very same complement of literal spent leaf IDs. -/
namespace BHPT.SmallCore
open SafePairs BlockEligibility BlockEligibility.Internal SampleFactorial.Tickets
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan
variable {F : Family b} {n Q T R : Nat} {δ : Rat}

structure SettledBlock (F : Family b) (δ : Rat) where
  state : State F
  core : FullCore state
  paid : List (Copy core.frames × Fin b)
  unique : (paid.map Prod.fst).Nodup
  free : ∀ v∈paid,v.2∉state.occupied ((MultiLeaf.copies core.frames).left v.1)
  heads : ∀ a∈paid,∀ c∈paid,
    (MultiLeaf.copies core.frames).left a.1=(MultiLeaf.copies core.frames).left c.1→a.2=c.2→a=c
  partition : (MultiLeaf.oldNames core.frames ++ paid.map Heavy.NativePrimary.paidName).Perm
    ((Edge.graphComplete b).edges.map Subtype.val)
  degree : (residualGraph core.frames (paid.map Prod.fst)).DegreeBand
    (exactMean F) (δ*exactMean F)
  factor : (residualGraph core.frames (paid.map Prod.fst)).Reserve (reserveSize (exactMean F))

namespace SettledBlock

noncomputable def ofHeavy (H : Heavy.PaidHeavy F δ) : SettledBlock F δ :=
  ⟨H.state,H.core,H.primary.paid,H.primary.paid_unique,H.primary.paid_head_free,
    fun a am c cm => H.primary.paid_guest_heads_distinct a c am cm,
    H.partition,H.degree,H.factor⟩

noncomputable def ofDiffuse (D : PaidBlock F T R δ) : SettledBlock F δ := by
  have same :
      (TicketRows.native_edges D.h.openGraph D.internal.serial).map Subtype.val =
        D.paid.map Heavy.NativePrimary.paidName := by
    rw [TicketRows.native_edges,List.map_map]
    calc
      _ = D.paid.attach.map (fun e => Heavy.NativePrimary.paidName (h:=D.h) e.val) := by
        apply List.map_congr_left
        intro x _
        change (TicketRows.native_edge D.h.openGraph D.internal.serial x).val=_
        rw [TicketRows.native_edge,Leaf.name_ofDistinct]
        rfl
      _ = _ := by
        conv => rhs; rw [←List.attach_map_subtype_val D.paid,List.map_map]
        rfl
  have bill := D.internal.partition
  rw [same] at bill
  exact ⟨D.E.block,D.h,D.paid,D.internal.unique,
    fun v m => of_decide_eq_true (D.internal.serial.all_fresh v m).2.2.2.2,
    fun _ am _ cm guest head => D.internal.serial.guest_head_unique
      (List.nodup_finRange _) am cm head guest,
    bill,D.degree,D.factor⟩

end SettledBlock

theorem settle_homogeneous (p : BlockParameters b n Q T R δ)
    (scale : 600000*precision R≤δ)
    (cut : Heavy.heavyBlockCutoff Q (BlockClass.maxRank R)≤n)
    (key : BlockClass.Code) (same : ∀ i,BlockClass.code F R n i=key)
    (lo : ∀ i,(n:Rat)/2≤((F i).size:Rat)) (hi : ∀ i,(F i).size≤2*n)
    (cores : ∀ i,(F i).coreCount≤T) :
    Nonempty (SettledBlock F δ) := by
  obtain ⟨size,split⟩ := Heavy.compile_homogeneous p cut key same lo hi cores
  rcases split with tiny | ⟨D⟩
  · obtain ⟨out⟩ := paid_diffuse p scale (F:=F) ⟨lo,hi,⟨_,size⟩,cores,tiny⟩
    exact ⟨.ofDiffuse out⟩
  · obtain ⟨out⟩ := (Classical.choice D).paid p
    exact ⟨.ofHeavy out⟩

def withinBlockCutoff (Q R : Nat) :=
  max (tinyDiffuseCutoff Q R) (Heavy.heavyBlockCutoff Q (BlockClass.maxRank R))

theorem settle_even (big : 1000000≤R) (groups : R≤Q)
    (scale : 600000*precision R≤δ) (budget : 125*δ≤sampleAlpha)
    (large : withinBlockCutoff Q R≤n)
    (F : Family (evenBlock Q n)) (key : BlockClass.Code)
    (same : ∀ i,BlockClass.code F R n i=key)
    (lower : ∀ i,(n:Rat)/2≤((F i).size:Rat)) (upper : ∀ i,(F i).size≤2*n)
    (cores : ∀ i,(F i).coreCount≤n/coreDen Q R) :
    Nonempty (SettledBlock F δ) := by
  have prior : 300000*precision R≤δ := by have h:=precision_pos big; grind
  exact settle_homogeneous (block_parameters big groups prior budget
    (Nat.le_trans (Nat.le_max_left _ _) large)) scale
    (Nat.le_trans (Nat.le_max_right _ _) large) key same lower upper cores

end BHPT.SmallCore
