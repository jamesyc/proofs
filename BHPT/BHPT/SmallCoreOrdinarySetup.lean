module
public import BHPT.SmallCoreOrdinarySourcePlan

@[expose] public section

/-! Instantiate one literal ordinary StepSetup from the actual
regular geometry, contact ledger, maximizing source plan and a
physically available high/private seed. No embedding is assumed
on pending original low vertices. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SlotJoin
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {O : Family c} {spare T₀ T e : Nat}
    (raw : RawLedger O n spare T₀ T (gap e))

noncomputable abbrev ordinaryStock (earlier : List (Edge (m+1+p))) :=
  Z.ordinaryBase (Edge.graphComplete _) earlier (Z.selectedPair C)

structure OrdinarySeed {i : Fin raw.ordinaryCount} {K r cut : Nat}
    {S : OrdinarySlots (raw.ordinary i) K r} (A : S.SourcePlan cut)
    (earlier : List (Edge (m+1+p))) (zone : List (Fin (m+1+p))) where
  map : PartialEmbedding (raw.ordinary i).graph (Z.ordinaryStock C earlier) (A.done++A.high)
  anchored : ∀ x∈A.done,map.image x∈Z.regLabels
  highBank : ∀ x∈A.high,map.image x∈Z.fringeLabels ∧ map.image x∉zone
  highCross : ∀ a∈Z.regLabels,∀ x∈A.high,
    (Z.ordinaryStock C earlier).Adj a (map.image x)
  toRows : ∀ x∈A.done++A.high,∀ y∈zone,(Z.ordinaryStock C earlier).Adj y (map.image x)

variable {Z C raw}

/-- Physical signs carried across the ordinary sequence. Only the
three explicit external quantities (prior safe damage, used low
degrees, and noncontact blacklist length) enter the room inequality. -/
noncomputable def build_ordinary_setup {i : Fin raw.ordinaryCount} {K r cut cycles : Nat}
    {S : OrdinarySlots (raw.ordinary i) K r} (A : S.SourcePlan cut)
    {earlier : List (Edge (m+1+p))} (oldND : earlier.Nodup)
    {zone : List (Fin (m+1+p))} (zoneFringe : zone⊆Z.fringeLabels)
    (initial : Z.OrdinarySeed C raw A earlier zone)
    (Q : OrdinaryDebit (Z.ordinaryStock C earlier) zone K cycles)
    (row : List (Edge (m+1+p))) (rowZone : vertices row⊆zone)
    (cross : ∀ y∈zone,∀ x∈Z.regLabels,(Z.ordinaryStock C earlier).Adj y x)
    (fresh : ∀ x∈A.done++A.high,∀ e∈Q.spent.edges,¬endpoint e (initial.map.image x))
    (otherBan : List (Fin (m+1+p))) (lostCap earlyCap : Nat)
    (past : ∀ x∈Z.regLabels,Q.spent.degree x≤lostCap)
    (earlierCap : ∀ i : Fin Z.l,∀ x : Fin (width n R),
      (Z.priorSafeDamage C earlier oldND).degree ((Z.regLoc i).toFun x)≤earlyCap)
    (large : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (K0 : 0<K) (eRoom : ordinaryGeometryDen K≤e)
    (nRoom : ordinaryGeometryDen K≤n) (big : 10^37*K≤n)
    (net : otherBan.length+lostCap+earlyCap+n/10000≤n/50) :
    S.StepSetup Q row (passive (totalEdges raw.ordinary) n) := by
  let base := Z.ordinaryStock C earlier
  let p' := passive (totalEdges raw.ordinary) n
  have n0 : 100≤n := by
    have h := Nat.mul_le_mul_left (10^37) (show 1≤K from K0)
    rw [Nat.mul_one] at h
    exact Nat.le_trans (by decide +kernel) (Nat.le_trans h big)
  have floorPos : 0<n/50 := by omega
  have floorRoom : n≤100*(n/50) := by omega
  have ban := ordinary_geometry_ban raw K K0 eRoom nRoom big
  have bRoom : OrdinaryDebit.banAllowance K p'≤n/10000 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm 10000 _ ▸ ban)
  have width := Z.ordinary_room_from_stock C earlier oldND large host thin
    (A.done++A.pending).length otherBan.length lostCap (OrdinaryDebit.banAllowance K p') earlyCap
    (OrdinarySlots.SourcePlan.size_low S A (raw.ordinaryFit i)) (by omega) earlierCap
  have safe : ∀ x∈Z.regLabels,
      (n/50+(A.done++A.pending).length)+otherBan.length+
        OrdinaryDebit.banAllowance K p'+lostCap≤
      (forestNeighbors (Z.safeAfter C earlier oldND) Z.regLabels x).length := by
    intro x xm
    obtain ⟨j,_,u,rfl⟩ := Z.block_labels_mem.mp xm
    exact width.2 j u
  let seed : PartialEmbedding (raw.ordinary i).graph Q.live (A.done++A.high) :=
    ⟨initial.map.image,initial.map.injectiveOn,by
      intro a b am bm ab
      have old := initial.map.adjacent am bm ab
      apply Classical.byContradiction
      intro no
      obtain ⟨e,em,xy⟩ := (debit_missing_iff base Q.spent old).mp no
      rcases xy with h|h
      · exact fresh a am e em (.inl h.1)
      · exact fresh a am e em (.inr h.1)⟩
  have offRegular (x : Fin (m+1+p)) (xm : x∈Z.regLabels) : x∉Z.fringeLabels := by
    obtain ⟨j,_,u,rfl⟩ := Z.block_labels_mem.mp xm
    exact Z.reg_addr_fringe j u
  exact {
    core := Z.regLabels
    safe := Z.safeAfter C earlier oldND
    otherBan := otherBan
    parent := fun x => x∈Z.regLabels
    done := A.done
    pending := A.pending
    fixed := A.high
    anchor := A.anchor
    seed := seed
    floor := n/50
    floorPos := floorPos
    lostCap := lostCap
    coreND := Z.block_labels_nd (List.nodup_finRange _)
    coreOff := fun x xm xz => offRegular x xm (zoneFringe xz)
    coverRow := rowZone
    cross := cross
    parentPool := fun _ h => h
    preparent := initial.anchored
    layout := A.sourceNodup
    cover := fun _ => A.cover.mem_iff.symm
    order := A.order
    safeBase := fun _ _ _ _ h => Z.safe_after_base C oldND h
    lost := past
    room := width.1
    safeRoom := safe
    notFixed := fun x xm a ah eq => offRegular x xm (eq.symm ▸ (initial.highBank a ah).1)
    seedBase := fun _ _ y yh _ a am => initial.highCross a am y yh
    seedRow := fun x xm y ym => initial.toRows x xm y (rowZone ym)
    seedOff := fun x xm => (List.mem_append.mp xm).elim
      (fun xd hz => offRegular _ (initial.anchored x xd) (zoneFringe hz))
      (fun xh => (initial.highBank x xh).2)
    seedUntouched := fresh
    anchorOutside := A.anchorOutside
    pendingOffAnchor := A.pendingOffAnchor
    top := A.top
    density := ordinary_geometry_density raw K (n/50) K0 eRoom nRoom floorRoom }

theorem make_ordinary_setup {i : Fin raw.ordinaryCount} {K r cut cycles : Nat}
    {S : OrdinarySlots (raw.ordinary i) K r} (A : S.SourcePlan cut)
    {earlier : List (Edge (m+1+p))} (oldND : earlier.Nodup)
    {zone : List (Fin (m+1+p))} (zoneFringe : zone⊆Z.fringeLabels)
    (initial : Z.OrdinarySeed C raw A earlier zone)
    (Q : OrdinaryDebit (Z.ordinaryStock C earlier) zone K cycles)
    (row : List (Edge (m+1+p))) (rowZone : vertices row⊆zone)
    (cross : ∀ y∈zone,∀ x∈Z.regLabels,(Z.ordinaryStock C earlier).Adj y x)
    (fresh : ∀ x∈A.done++A.high,∀ e∈Q.spent.edges,¬endpoint e (initial.map.image x))
    (otherBan : List (Fin (m+1+p))) (lostCap earlyCap : Nat)
    (past : ∀ x∈Z.regLabels,Q.spent.degree x≤lostCap)
    (earlierCap : ∀ i : Fin Z.l,∀ x : Fin (width n R),
      (Z.priorSafeDamage C earlier oldND).degree ((Z.regLoc i).toFun x)≤earlyCap)
    (large : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (K0 : 0<K) (eRoom : ordinaryGeometryDen K≤e)
    (nRoom : ordinaryGeometryDen K≤n) (big : 10^37*K≤n)
    (net : otherBan.length+lostCap+earlyCap+n/10000≤n/50) :
    Nonempty (S.StepSetup Q row (passive (totalEdges raw.ordinary) n)) :=
  ⟨build_ordinary_setup A oldND zoneFringe initial Q row rowZone cross fresh otherBan
    lostCap earlyCap past earlierCap large host thin K0 eRoom nRoom big net⟩

end BHPT.SmallCore.Regular.Layout
