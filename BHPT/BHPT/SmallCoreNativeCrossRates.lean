module
public import BHPT.SmallCoreNativeFinalReceipt
public import BHPT.SmallCoreAssistedDebitUpdate

@[expose] public section

/-! Cross traffic at donor labels. A touched high donor has a unique
owner in the combined unrestricted roster. In particular ordinary and
giant debits at that label cannot be charged additively. -/
namespace BHPT.SmallCore.Assisted

theorem target_iff {E : List (Edge w)} {R : List (Fin w)} {x y : Fin w} :
    y∈targetsInto E R x ↔ Orientation.name (x,y)∈E.map Subtype.val ∧ y∈R := by
  refine ⟨fun h => ?_,fun ⟨h,hy⟩ => old_target_into h hy⟩
  obtain ⟨hit,yR⟩ := List.mem_filter.mp h
  obtain ⟨e,em,atY⟩ := List.mem_map.mp hit
  have xE : x=Edge.low e ∨ x=Edge.high e := of_decide_eq_true (List.mem_filter.mp em).2
  refine ⟨List.mem_map.mpr ⟨e,(List.mem_filter.mp em).1,?_⟩,of_decide_eq_true yR⟩
  calc
    e.val=(Edge.ofDistinct x (other x e) (other_ne x e xE)).val :=
      congrArg Subtype.val (other_recovers x e xE).symm
    _=Orientation.name (x,other x e) := Leaf.name_ofDistinct _
    _=Orientation.name (x,y) := by rw [atY]

theorem target_degree (A : Graph w) (R : List (Fin w)) (x : Fin w) :
    (targetsInto A.edges R x).length≤A.degree x := by
  refine Nat.le_trans List.filter_sublist.length_le ?_
  rw [debitTargets,List.length_map]
  exact Nat.le_refl _

end BHPT.SmallCore.Assisted

namespace BHPT.SmallCore.Regular.Layout.NativeLowPhases
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin Assisted
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {H : Graph (m+1+p)} {B : PhysicalOrdinaryInput U H}
  {cut giantThreshold ordinaryThreshold : Nat} {E : List (Edge (m+1+p))}
  {zone : List (Fin (m+1+p))}
  (A : Z.NativeLowPhases C B cut giantThreshold ordinaryThreshold E zone)

private theorem keyed {α β : Type} {L : List α} {f : α→β}
    (h : (L.map f).Nodup) {a b : α} (ha : a∈L) (hb : b∈L) (eq : f a=f b) : a=b := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    have u := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl|ha' <;> rcases List.mem_cons.mp hb with rfl|hb'
    · rfl
    · exact False.elim (u.1 (List.mem_map.mpr ⟨_,hb',eq.symm⟩))
    · exact False.elim (u.1 (List.mem_map.mpr ⟨_,ha',eq⟩))
    · exact ih u.2 ha' hb'

theorem fringe_not_reg {x : Fin (m+1+p)} (xf : x∈Z.fringeLabels) : x∉Z.regLabels := by
  intro xr
  obtain ⟨j,_,u,eq⟩ := Z.block_labels_mem.mp xr
  exact Z.reg_addr_fringe j u (eq.symm ▸ xf)

theorem ordinary_high_cross {x y : Fin (m+1+p)} (xf : x∈Z.fringeLabels) (xz : x∉zone)
    (hit : y∈targetsInto A.ordinary.debit.spent.edges Z.regLabels x) :
    ∃ t∈A.ordinary.history,∃ u∈(A.bank.plan t.i).high,
      (A.bank.seed t.i).map.image u=x ∧ t.embed.image u=x ∧
      y∈targetsInto (t.embed.payment (fun _ => true)) Z.regLabels x := by
  rw [←A.ordinary.bill] at hit
  obtain ⟨nm,yr⟩ := target_iff.mp hit
  obtain ⟨d,dm,dn⟩ := List.mem_map.mp nm
  obtain ⟨t,tm,paid⟩ := List.mem_flatMap.mp dm
  have localHit : y∈targetsInto (t.embed.payment (fun _ => true)) Z.regLabels x :=
    old_target_into (List.mem_map.mpr ⟨_,paid,dn⟩) yr
  obtain ⟨⟨u,_,_,_,ux,_,_⟩,_⟩ := actual_debit_contact t.embed (fun _ => true) localHit
  have h := ((A.invariant.site t tm u).resolve_left (fun h => fringe_not_reg xf (ux ▸ h))).resolve_left
    (fun h => xz (ux ▸ h))
  exact ⟨t,tm,u,h.1,h.2.symm.trans ux,ux,localHit⟩

theorem ordinary_cross_budget {x : Fin (m+1+p)} (xf : x∈Z.fringeLabels) (xz : x∉zone) :
    (targetsInto A.ordinary.debit.spent.edges Z.regLabels x).length≤n-spare := by
  let L := targetsInto A.ordinary.debit.spent.edges Z.regLabels x
  by_cases h : ∃ y,y∈L
  · obtain ⟨y,ym⟩ := h
    obtain ⟨t,tm,u,uh,ux,tu,_⟩ := A.ordinary_high_cross xf xz ym
    have sub : L⊆targetsInto (t.embed.payment (fun _ => true)) Z.regLabels x := by
      intro z zm
      obtain ⟨b,bm,v,vh,vx,_,bz⟩ := A.ordinary_high_cross xf xz zm
      have eq : t.i=b.i := Classical.byContradiction fun ne => A.bank.interGuest t.i b.i ne
        _ (List.mem_append_right _ uh) _ (List.mem_append_right _ vh) (ux.trans vx.symm)
      have same : t=b := keyed (f:=OrdinaryReplay.PaidGuest.i)
        (A.ordinary.complete_order.symm ▸ List.nodup_finRange _) tm bm eq
      exact same.symm ▸ bz
    have nd : L.Nodup := (debit_targets_nodup A.ordinary.debit.spent.nodup x).filter _
    refine Nat.le_trans (nd.length_le_of_subset sub)
      (Nat.le_trans (target_degree (t.embed.paymentGraph (fun _ => true)) _ _) ?_)
    rw [←tu]
    exact Nat.le_trans (t.embed.payment_degree _ ((B.slots t.i).fills u)) (U.degreeCap t.i u)
  · have eq : L=[] := List.eq_nil_iff_forall_not_mem.mpr (fun y ym => h ⟨y,ym⟩)
    change L.length≤_
    simp [eq]

theorem giant_cross {x y : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (xf : x∈Z.fringeLabels)
    (hit : y∈targetsInto A.giants.settled.ledger Z.regLabels x) :
    ∃ t∈A.giants.settled.history,y∈t.2.labels ∧
      x∈(seedLive U.unrestricted cut U.unrestrictedPivot t.1).map
        (Z.completeHighSeed A.giants.high giantSeedDefault t.1).image := by
  obtain ⟨nm,yr⟩ := target_iff.mp hit
  have rev : Orientation.name (y,x)∈A.giants.settled.ledger.map Subtype.val :=
    (Orientation.name_swap (x,y)).symm ▸ nm
  rw [GiantForestState.ledger,giantPaid,List.map_append,List.mem_append] at rev
  have old := Z.giant_fringe_base_ends A.giants.high giantSeedDefault run A.giants.pivot_in_fringe U.giantTags
  obtain ⟨d,dm,de⟩ := List.mem_map.mp (rev.resolve_left (Z.no_base_regular_contact _ old yr))
  obtain ⟨t,tm,dp⟩ := List.mem_flatMap.mp dm
  exact ⟨t,tm,t.2.contact (fringe_not_reg xf) (List.mem_map.mpr ⟨d,dp,de⟩)⟩

theorem giant_high_cross {x y : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (xf : x∈Z.fringeLabels) (xp : x∉primaryLabels (sort_family U.regular) m p D)
    (hit : y∈targetsInto A.giants.settled.ledger Z.regLabels x) :
    ∃ t∈A.giants.settled.history,y∈t.2.labels ∧
      ∃ s,s.val.1=t.1 ∧ A.giants.high.donor.image s=x := by
  obtain ⟨t,tm,yl,planted⟩ := A.giant_cross run xf hit
  obtain ⟨u,um,eq⟩ := List.mem_map.mp planted
  change A.giants.high.seedImage giantSeedDefault t.1 u=x at eq
  rcases (mem_seed_live t.1 u).mp um with piv|hi
  · rw [A.giants.high.seed_at_pivot giantSeedDefault piv] at eq
    obtain ⟨r,rm,key⟩ := A.giants.pivot_in_fringe _ _ piv
    exact False.elim (xp (List.mem_map.mpr ⟨r,rm,key.symm.trans eq⟩))
  · rw [A.giants.high.seed_at_high giantSeedDefault hi] at eq
    exact ⟨t,tm,yl,⟨⟨t.1,u⟩,hi⟩,rfl,eq⟩

theorem giant_cross_budget {x : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (xf : x∈Z.fringeLabels) (xp : x∉primaryLabels (sort_family U.regular) m p D)
    (ss : spare≤n) (pos : 1≤cut) :
    (targetsInto A.giants.settled.ledger Z.regLabels x).length≤2*spare := by
  let L := targetsInto A.giants.settled.ledger Z.regLabels x
  by_cases h : ∃ y,y∈L
  · obtain ⟨y,ym⟩ := h
    obtain ⟨t,tm,_,s,sk,sx⟩ := A.giant_high_cross run xf xp ym
    have sub : L⊆t.2.labels := by
      intro z zm
      obtain ⟨b,bm,zb,w,wk,wx⟩ := A.giant_high_cross run xf xp zm
      have eq : t.1=b.1 := sk.symm.trans ((congrArg (fun l => l.val.1)
        (A.giants.high.donor.injective (sx.trans wx.symm))).trans wk)
      have same : t=b := keyed (f:=fun r => r.1)
        (A.giants.settled.keys.symm ▸ U.giantTags_nodup) tm bm eq
      exact same.symm ▸ zb
    have nd : L.Nodup := (debit_targets_nodup A.giants.settled.unique x).filter _
    have tag : t.1∈U.giantTags := A.giants.settled.keys ▸ List.mem_map.mpr ⟨t,tm,rfl⟩
    refine Nat.le_trans (nd.length_le_of_subset sub) ?_
    rw [GiantForestRow.labels,List.length_map]
    exact Nat.le_of_lt (giant_roster_size U.unrestrictedPivot U.unrestrictedRoot t.1 pos
      (U.unrestricted_pivot_exact t.1 tag) n spare (U.unrestricted_giant_size t.1 tag)
      ss (U.unrestricted_giant_root t.1 tag))
  · have eq : L=[] := List.eq_nil_iff_forall_not_mem.mpr (fun y ym => h ⟨y,ym⟩)
    change L.length≤_
    simp [eq]

theorem ordinary_excludes_giant {x y : Fin (m+1+p)}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (xf : x∈Z.fringeLabels) (xz : x∉zone)
    (hit : y∈targetsInto A.ordinary.debit.spent.edges Z.regLabels x) :
    targetsInto A.giants.settled.ledger Z.regLabels x=[] := by
  obtain ⟨t,_,u,uh,ux,_,_⟩ := A.ordinary_high_cross xf xz hit
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro z zm
  obtain ⟨b,bm,_,seed⟩ := A.giant_cross run xf zm
  have tag : b.1∈U.giantTags := A.giants.settled.keys ▸ List.mem_map.mpr ⟨b,bm,rfl⟩
  rw [A.address t.i u uh] at ux
  exact ordinary_high_not_giant_fixed (Q:=A.giants.high) (fallback:=giantSeedDefault)
    (U.ordinaryTag_not_giant t.i)
    (U.ordinaryHighSite cut t.i u ((A.bank.plan t.i).validHigh u uh)) rfl
    b.1 tag (ux.symm ▸ seed)

theorem joint_donor_budget {x : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (xf : x∈Z.fringeLabels) (xp : x∉primaryLabels (sort_family U.regular) m p D) (xz : x∉zone)
    (sep : 3*spare≤n) (pos : 1≤cut) :
    (targetsInto A.paid Z.regLabels x).length≤n-spare := by
  rw [paid,target_into_append,List.length_append]
  by_cases h : ∃ y,y∈targetsInto A.ordinary.debit.spent.edges Z.regLabels x
  · obtain ⟨y,ym⟩ := h
    rw [A.ordinary_excludes_giant run xf xz ym,List.length_nil,Nat.zero_add]
    exact A.ordinary_cross_budget xf xz
  · have eq := List.eq_nil_iff_forall_not_mem.mpr
      (fun y ym => h ⟨y,ym⟩ : ∀ y,y∉targetsInto A.ordinary.debit.spent.edges Z.regLabels x)
    rw [eq,List.length_nil,Nat.add_zero]
    exact Nat.le_trans (A.giant_cross_budget run xf xp (by omega) pos) (by omega)

theorem off_high_giant {x : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (xf : x∈Z.fringeLabels) (xp : x∉primaryLabels (sort_family U.regular) m p D)
    (xh : x∉Z.highLabels) :
    targetsInto A.giants.settled.ledger Z.regLabels x=[] := by
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro y hit
  obtain ⟨_,_,_,s,_,sx⟩ := A.giant_high_cross run xf xp hit
  exact xh (sx ▸ A.giants.high.donor.in_union s)

theorem off_high_ordinary {x : Fin (m+1+p)} (xf : x∈Z.fringeLabels) (xz : x∉zone)
    (xh : x∉Z.highLabels) :
    ∀ y,Orientation.name (x,y)∉A.ordinary.debit.spent.edges.map Subtype.val := by
  intro y hit
  rw [←A.ordinary.bill] at hit
  obtain ⟨d,dm,dn⟩ := List.mem_map.mp hit
  obtain ⟨t,tm,paid⟩ := List.mem_flatMap.mp dm
  obtain ⟨u,_,_,_,ux,_,_⟩ := t.embed.payment_contact (fun _ => true) (List.mem_map.mpr ⟨d,paid,dn⟩)
  have h := ((A.invariant.site t tm u).resolve_left (fun h => fringe_not_reg xf (ux ▸ h))).resolve_left
    (fun h => xz (ux ▸ h))
  have eq := (A.address t.i u h.1).symm.trans (h.2.symm.trans ux)
  exact xh (eq ▸ A.giants.high.donor.in_union _)

theorem off_high_empty {x : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (xf : x∈Z.fringeLabels) (xp : x∉primaryLabels (sort_family U.regular) m p D)
    (xz : x∉zone) (xh : x∉Z.highLabels) :
    targetsInto A.paid Z.regLabels x=[] := by
  rw [paid,target_into_append,A.off_high_giant run xf xp xh,List.nil_append]
  exact List.eq_nil_iff_forall_not_mem.mpr fun y hit => A.off_high_ordinary xf xz xh y
    (target_iff.mp hit).1

theorem zone_paid_rate {x : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (ez : zone⊆Z.exceptionalLabels) (xz : x∈zone) :
    (targetsInto A.paid Z.regLabels x).length≤64*I*passive (totalEdges U.ordinary) n := by
  have xe := ez xz
  rw [paid,target_into_append,A.off_high_giant run (Z.exceptional_fringe xe)
    (Z.exceptional_outside_primary xe) (Z.exceptional_outside_high xe),List.nil_append]
  exact Nat.le_trans (target_degree A.ordinary.debit.spent _ _) (Nat.le_trans
    (A.ordinary.debit.charge x xz) (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)))

theorem donor_paid_rate {x : Fin (m+1+p)} (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (ez : zone⊆Z.exceptionalLabels) (xd : x∈Z.donorLabels) (sep : 3*spare≤n) (pos : 1≤cut) :
    (targetsInto A.paid Z.regLabels x).length≤n-spare ∧
    (x∉Z.highLabels→targetsInto A.paid Z.regLabels x=[]) := by
  obtain ⟨xf,xp⟩ := Hall.mem_without.mp (Z.donor_sub_outer xd)
  have xz : x∉zone := fun hz => (List.nodup_append.mp (List.nodup_append.mp
    (Z.exceptional_palette_partition.nodup_iff.mpr Z.fringe_nodup)).2.1).2.2 x xd x (ez hz) rfl
  exact ⟨A.joint_donor_budget run xf xp xz sep pos,A.off_high_empty run xf xp xz⟩

theorem primary_ordinary_free {x : Fin (m+1+p)} (ez : zone⊆Z.exceptionalLabels)
    (xp : x∈primaryLabels (sort_family U.regular) m p D) :
    ∀ y,Orientation.name (x,y)∉A.ordinary.debit.spent.edges.map Subtype.val := by
  have xf := Z.special_palettes.mem_iff.mp (List.mem_append_left _ xp)
  have xz : x∉zone := fun h => Z.exceptional_outside_primary (ez h) xp
  exact A.off_high_ordinary xf xz (fun h => (List.nodup_append.mp Z.special_palettes_nodup).2.2
    x xp x (List.mem_append_left _ h) rfl)

end BHPT.SmallCore.Regular.Layout.NativeLowPhases
