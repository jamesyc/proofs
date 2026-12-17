module
public import BHPT.SmallCoreSpecialBills

@[expose] public section

namespace BHPT.SmallCore.Regular
open MultiLeaf
namespace LeafGroup
variable {F : Family g} {w : Nat} (L : LeafGroup F w)
abbrev poses := L.frame.live.map L.frame.placed.image
abbrev tails := L.frame.pending.map (L.frame.placed.image ∘ L.frame.parent)
abbrev atTail (x : Fin w) := L.tails.filter (fun y => decide (y=x))
end LeafGroup

namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem reg_off_fringe {x : Fin (m+1+p)} (xr : x∈Z.regLabels) : x∉Z.fringeLabels := by
  obtain ⟨i,_,u,rfl⟩ := Z.block_labels_mem.mp xr
  exact Z.reg_addr_fringe i u

/-- One original tree assigned an actual primary label.  Live images other
than that label use only donors and regular blocks; the latter are the
pairwise disjoint bans in the primary Hall argument. -/
structure Crown (spare : Nat) where
  guest : Fin g
  tree : Tree
  eq : tree=F guest
  frame : Frame tree (Edge.graphComplete (m+1+p))
  liveND : frame.live.Nodup
  used : slot F m guest∈excluded F m D
  planted : activeHost p (slot F m guest)∈frame.live.map frame.placed.image
  region : ∀ y∈frame.live.map frame.placed.image,
    y=activeHost p (slot F m guest) ∨ y∈Z.donorLabels ∨ y∈Z.regLabels
  few : headLoss Z.regLabels (frame.live.map frame.placed.image)≤2*spare
  tails : ∀ y∈frame.pending.map (frame.placed.image ∘ frame.parent),
    y=activeHost p (slot F m guest) ∨ y∈Z.donorLabels

namespace Crown
variable {Z} {spare : Nat} (c : Z.Crown spare)

def group : LeafGroup F (m+1+p) :=
  ⟨c.tree,[c.guest],fun ok => NamedRoster.singleton c.guest c.eq ok,c.frame⟩

abbrev key := slot F m c.guest
abbrev center := activeHost p c.key
abbrev rich : Prop := n ≤ 10*(c.group.atTail c.center).length
abbrev bans := c.group.poses.filter (fun y => decide (y∈Z.regLabels))
def Compatible (c d : Z.Crown spare) : Prop :=
  c.center=d.center → ∀ y∈c.bans,y∉d.bans

end Crown
end Layout
end BHPT.SmallCore.Regular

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

open MultiLeaf

noncomputable abbrev TrialRow := (i : Fin (U.giantNames.length+U.ordinaryCount)) ×
    Z.GiantForestRow C (seedLive U.unrestricted cut U.unrestrictedPivot)
      (lowGiantRoster (cut:=cut) U.unrestrictedPivot U.unrestrictedRoot)
      (Z.completeHighSeed A.giants.high giantSeedDefault) i

variable (t : A.TrialRow) (tm : t∈A.giants.settled.history)

theorem key_valid (tm : t∈A.giants.settled.history) : t.1∈U.giantTags := by
  rw [←A.giants.settled.keys]
  exact List.mem_map.mpr ⟨t,tm,rfl⟩

theorem key_bin (tm : t∈A.giants.settled.history) (r : Fin U.count) :
    A.giants.high.bin t.1=activeHost p (slot (sort_family U.regular) m (U.allocatorOrigin r t.1)) := by
  have h := A.key_valid t tm
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  rw [←eq,A.giants.actualBin,U.allocatorOrigin_slot]
  simp only [plantedPivotBin,Fin.addCases_left]

noncomputable def giantFrame (tm : t∈A.giants.settled.history) (cut0 : 1≤cut) :
    Frame (U.unrestricted t.1) (Edge.graphComplete (m+1+p)) :=
  let pivot := U.unrestricted_pivot_exact _ (A.key_valid t tm)
  let cover := giant_roster_exact (cut:=cut) U.unrestrictedPivot U.unrestrictedRoot t.1 cut0 pivot
  { live := lowGiantRoster (cut:=cut) U.unrestrictedPivot U.unrestrictedRoot t.1++
      seedLive U.unrestricted cut U.unrestrictedPivot t.1
    pending := withheldLeaves _ (U.unrestrictedRoot t.1)
    placed := t.2.embedding.overComplete
    pendingND := withheld_distinct _ _
    separate := fun x h xp =>
      (List.nodup_append.mp (cover.nodup_iff.mpr (List.nodup_finRange _))).2.2 x h x xp rfl
    cover := fun x => List.mem_append.mp (cover.mem_iff.mpr (List.mem_finRange x))
    parent := fun _ => U.unrestrictedRoot t.1
    parentLive := fun _ _ => List.mem_append_right _ ((mem_seed_live _ _).mpr (.inl pivot))
    parentEdge := fun _ xp => (U.unrestricted t.1).graph.adj_symm ((withheld_degree _ _ _ xp).2)
    onlyParent := fun _ xp y => withheld_only_parent _ _ _ y xp }

theorem giant_fixed_label (x : Fin (U.unrestricted t.1).order)
    (xm : x∈seedLive U.unrestricted cut U.unrestrictedPivot t.1) :
    t.2.embedding.image x=A.giants.high.bin t.1 ∨ t.2.embedding.image x∈Z.donorLabels := by
  rw [t.2.stable _ xm]
  change A.giants.high.seedImage giantSeedDefault t.1 x=_ ∨
    A.giants.high.seedImage giantSeedDefault t.1 x∈Z.donorLabels
  rcases (mem_seed_live _ _).mp xm with a|b
  · exact .inl (A.giants.high.seed_at_pivot _ a)
  · right
    rw [A.giants.high.seed_at_high _ b]
    exact (List.mem_append.mp (A.giants.high.donor.in_union _)).elim
      (fun h => Z.donor0_sub h) (fun h => Z.donor1_sub h)

theorem giant_bans (tm : t∈A.giants.settled.history) (cut0 : 1≤cut) :
    (((A.giantFrame t tm cut0).live.map (A.giantFrame t tm cut0).placed.image).filter
      (fun y => decide (y∈Z.regLabels)))=t.2.labels := by
  let fixed := seedLive U.unrestricted cut U.unrestrictedPivot t.1
  let pred := fun y => decide (y∈Z.regLabels)
  have none : (fixed.map t.2.embedding.image).filter pred=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro y ym hy
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp ym
    apply Z.reg_off_fringe (of_decide_eq_true hy)
    rcases A.giant_fixed_label t u um with e|d
    · obtain ⟨x,xm,eq⟩ := A.giants.pivot_in_fringe _ _
        (U.unrestricted_pivot_exact _ (A.key_valid t tm))
      rw [e,eq]
      exact Z.primary_sub_fringe (List.mem_map.mpr ⟨x,xm,rfl⟩)
    · exact (Hall.mem_without.mp (Z.donor_sub_outer d)).1
  have yes : t.2.labels.filter pred=t.2.labels := by
    apply List.filter_eq_self.mpr
    intro y ym
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp ym
    exact decide_eq_true (t.2.regular _ um)
  rw [show (A.giantFrame t tm cut0).live.map (A.giantFrame t tm cut0).placed.image =
      t.2.labels++(fixed.map t.2.embedding.image) from List.map_append,
      List.filter_append,yes,none,List.append_nil]

theorem giant_root_eq (tm : t∈A.giants.settled.history) :
    t.2.embedding.image (U.unrestrictedRoot t.1)=A.giants.high.bin t.1 := by
  have pvt := U.unrestricted_pivot_exact _ (A.key_valid t tm)
  exact (t.2.stable _ ((mem_seed_live _ _).mpr (.inl pvt))).trans
    (A.giants.high.seed_at_pivot _ pvt)

noncomputable def giantCrown (tm : t∈A.giants.settled.history)
    (r : Fin U.count) (cut0 : 1≤cut) (ss : spare≤n) : Z.Crown spare where
  guest := U.allocatorOrigin r t.1
  tree := U.unrestricted t.1
  eq := by
    obtain ⟨j,_,eq⟩ := List.mem_map.mp (A.key_valid t tm)
    rw [←eq,U.allocatorOrigin_slot,U.unrestricted_giant]
  frame := A.giantFrame t tm cut0
  liveND := giant_roster_nodup _ _ _
  used := by
    obtain ⟨x,xm,hx⟩ := A.giants.pivot_in_fringe _ _
      (U.unrestricted_pivot_exact _ (A.key_valid t tm))
    have eq := hx.symm.trans (A.key_bin t tm r)
    have id := Fin.ext (congrArg (fun u : Fin (m+1+p) => u.val) eq) (n:=m+1)
    exact id ▸ xm
  planted := List.mem_map.mpr ⟨U.unrestrictedRoot t.1,List.mem_append_right _
      ((mem_seed_live _ _).mpr (.inl (U.unrestricted_pivot_exact _ (A.key_valid t tm)))),
      (A.giant_root_eq t tm).trans (A.key_bin t tm r)⟩
  region := by
    intro y ym
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp ym
    rcases List.mem_append.mp um with a|b
    · exact .inr (.inr (t.2.regular _ a))
    · rcases A.giant_fixed_label t _ b with h|h
      · exact .inl (h.trans (A.key_bin t tm r))
      · exact .inr (.inl h)
  few := by
    rw [headLoss,A.giant_bans t tm cut0,GiantForestRow.labels,List.length_map]
    have key := A.key_valid t tm
    exact Nat.le_of_lt (giant_roster_size _ _ _ cut0 (U.unrestricted_pivot_exact _ key)
      _ _ (U.unrestricted_giant_size _ key) ss (U.unrestricted_giant_root _ key))
  tails := by
    intro y ym
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ym
    exact .inl ((A.giant_root_eq t tm).trans (A.key_bin t tm r))

theorem giantCrown_rich (tm : t∈A.giants.settled.history) (r : Fin U.count)
    (cut0 : 1≤cut) (ss : spare≤n) (small : 10*spare≤n) :
    (A.giantCrown t tm r cut0 ss).rich := by
  let c := A.giantCrown t tm r cut0 ss
  have all : c.group.atTail c.center=c.group.tails := by
    apply List.filter_eq_self.mpr
    intro y ym
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ym
    exact decide_eq_true ((A.giant_root_eq t tm).trans (A.key_bin t tm r))
  have key := A.key_valid t tm
  change n≤10*(c.group.atTail c.center).length
  rw [all,LeafGroup.tails,List.length_map]
  exact giant_primary_stock _ _ _ (U.unrestricted_giant_size _ key) small
    (U.unrestricted_giant_root _ key)

theorem giantCrown_bill (tm : t∈A.giants.settled.history) (r : Fin U.count)
    (cut0 : 1≤cut) (ss : spare≤n) :
    ((Z.fixedSeedBill A.giants.high giantSeedDefault t.1++t.2.paid).map Subtype.val).Perm
      ((A.giantCrown t tm r cut0 ss).group.old.map Subtype.val) := by
  apply PartialEmbedding.seed_low_permutation _ t.2.embedding t.2.stable
  exact fun x h m => ((giant_roster_mem _ _ _ x).mp m).1 h

end BHPT.SmallCore.Regular.Layout.NativeLowPhases
