module
public import BHPT.SmallCoreNativeOrdinarySeed

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {cut threshold : Nat} {E : List (Edge (m+1+p))} {reserved : List (Fin (m+1+p))}
  (A : Z.NativeGiantRound U C cut threshold E reserved)

theorem NativeGiantRound.row_stock
    (H : Graph (m+1+p)) (available : H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges)
    (ends : ∀ d∈H.edges,d.low∈Z.exceptionalLabels ∧ d.high∈Z.exceptionalLabels) :
    H.edges⊆(Z.ordinaryStock C A.settled.ledger).edges := by
  intro d dm
  have ⟨a,b⟩ := ends d dm
  have af := Z.exceptional_fringe a; have bf := Z.exceptional_fringe b
  have nr {x : Fin (m+1+p)} (f : x∈Z.fringeLabels) : x∉Z.regLabels := by
    intro h
    obtain ⟨j,_,u,eq⟩ := Z.block_labels_mem.mp h
    exact Z.reg_addr_fringe j u (eq.symm ▸ f)
  have name : Orientation.name (d.low,d.high)=d.val := by
    have le : d.low.val≤d.high.val := Nat.le_of_lt d.property
    rw [Orientation.name,ite_eq_left le]; rfl
  have free : d∉A.settled.ledger := by
    intro paid
    have early := (A.settled.fringe_only (nr af) (nr bf)).mp (List.mem_map.mpr ⟨d,paid,name.symm⟩)
    obtain ⟨v,vm,ve⟩ := List.mem_map.mp early
    have same : v=d := Subtype.ext (ve.trans name)
    subst v
    rcases List.mem_append.mp vm with early|seed
    · have unoccupied := (mem_debitForest.mp (available dm)).2
      rcases List.mem_append.mp early with int|sp
      · exact unoccupied (List.mem_append_left _ (Z.fringe_internal_sub int))
      · exact unoccupied (List.mem_append_right _ sp)
    · obtain ⟨i,_,sm⟩ := List.mem_flatMap.mp seed
      obtain ⟨v,vm,_,_,eq,_,_⟩ := (Z.completeHighSeed A.high giantSeedDefault i).payment_contact _
        (List.mem_map.mpr ⟨d,sm,name.symm⟩)
      exact Z.exceptional_outside_fixed A.high giantSeedDefault A.pivot_in_fringe a i
        (List.mem_map.mpr ⟨v,vm,eq⟩)
  exact OrdinaryPolicy.mem_policy.mpr ⟨mem_debitForest.mpr ⟨Edge.mem_complete _,free⟩,.inl af⟩

variable {H : Graph (m+1+p)} (B : PhysicalOrdinaryInput U H)
variable (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
variable (lane : Fin U.ordinaryCount→Fin (m+1+p)) (laneR : ∀ i,lane i∈Z.regLabels)
variable (laneInj : ∀ i j,lane i=lane j→i=j) (laneList : ∀ i,lane i∈reserved)
variable (zone : List (Fin (m+1+p))) (zoneE : zone⊆Z.exceptionalLabels)

noncomputable def NativeGiantRound.ordinaryBank
    (plan : ∀ i : Fin U.ordinaryCount,(B.slots i).SourcePlan cut) :
    Z.OrdinaryBank C B A.settled.ledger zone cut := by
  let seed := fun i => A.ordinary_seed_ready (plan i) lane run laneR zoneE
  have low (i : Fin U.ordinaryCount) (v : Fin (U.ordinary i).order) (m : v∈(plan i).done) :
      (seed i).map.image v=lane i := A.ordinary_seed_low (plan i) lane m
  have hi (i : Fin U.ordinaryCount) (v : Fin (U.ordinary i).order) (m : v∈(plan i).high) :
      (seed i).map.image v=A.high.donor.image (U.ordinaryHighSite cut i v ((plan i).validHigh v m)) :=
    A.ordinary_seed_high (plan i) lane m
  refine ⟨plan,seed,reserved++Z.highLabels,?_,?_⟩
  · intro i v vm
    rcases List.mem_append.mp vm with d|h
    · rw [low i v d]; exact List.mem_append_left _ (laneList i)
    · rw [hi i v h]; exact List.mem_append_right _ (A.high.donor.in_union _)
  · intro i j ne v vm w wm eq
    rcases List.mem_append.mp vm with a|a <;> rcases List.mem_append.mp wm with b|b
    · exact ne (laneInj i j ((low i v a).symm.trans (eq.trans (low j w b))))
    · have uf := (seed j).highBank w b |>.1
      obtain ⟨k,_,s,addr⟩ := Z.block_labels_mem.mp (laneR i)
      exact Z.reg_addr_fringe k s ((addr.trans ((low i v a).symm.trans eq)).symm ▸ uf)
    · have uf := (seed i).highBank v a |>.1
      obtain ⟨k,_,s,addr⟩ := Z.block_labels_mem.mp (laneR j)
      exact Z.reg_addr_fringe k s ((addr.trans ((low j w b).symm.trans eq.symm)).symm ▸ uf)
    · have same := A.high.donor.injective ((hi i v a).symm.trans (eq.trans (hi j w b)))
      have source := congrArg (fun v => v.val.1) same
      exact ne (Fin.ext (Nat.add_left_cancel (congrArg (fun v : Fin
        (U.giantNames.length+U.ordinaryCount) => v.val) source)))

include A B run lane laneR laneInj laneList zone zoneE in
theorem NativeGiantRound.run_ordinary
    (available : H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges)
    (rowEnds : ∀ d∈H.edges,d.low∈zone ∧ d.high∈zone)
    (own : (i : Fin U.ordinaryCount)→Edge (U.ordinary i).order→Bool)
    (I0 : 0<I) (eRoom : ordinaryGeometryDen (64*I)≤e)
    (nRoom : ordinaryGeometryDen (64*I)≤n) (big : 10^37*(64*I)≤n)
    (ordinaryThreshold : Nat) (ordinaryPos : 0<ordinaryThreshold)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (net : reserved.length+Z.highLabels.length+(2*totalEdges U.ordinary)/ordinaryThreshold+
      (ordinaryThreshold+cut)+(threshold+cut)+n/10000≤n/50)
    (sourceRoom : ∀ i,2*(U.row B.rows.rows i).length<(U.ordinary i).order) :
    ∃ K : Z.OrdinaryBank C B A.settled.ledger zone cut,
      ∃ S : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=A.settled.ledger) (zone:=zone) own U.ordinaryCount,
        WholeInvariant own K ordinaryThreshold U.ordinaryCount S ∧
        ∀ i v,(h : v∈(K.plan i).high) →
          (K.seed i).map.image v=A.high.donor.image (U.ordinaryHighSite cut i v ((K.plan i).validHigh v h)) := by
  classical
  let plan := fun i => Classical.choice ((B.slots i).source_plan cut (sourceRoom i))
  let K := A.ordinaryBank B run lane laneR laneInj laneList zone zoneE plan
  have fringe : zone⊆Z.fringeLabels := fun {_} h => Z.exceptional_fringe (zoneE h)
  have rowGeom : ∀ d∈H.edges,d.low∈Z.exceptionalLabels ∧ d.high∈Z.exceptionalLabels :=
    fun d dm => ⟨zoneE (rowEnds d dm).1,zoneE (rowEnds d dm).2⟩
  have cross : ∀ y∈zone,∀ x∈Z.regLabels,(Z.ordinaryStock C A.settled.ledger).Adj y x := by
    intro _ y _ x
    exact Z.exceptional_to_regular_available A.high giantSeedDefault A.pivot_in_fringe A.settled run (zoneE y) x
  have room : K.roster.length+(2*totalEdges U.ordinary)/ordinaryThreshold+
      (ordinaryThreshold+cut)+(threshold+cut)+n/10000≤n/50 := by
    change (reserved++Z.highLabels).length+(2*totalEdges U.ordinary)/ordinaryThreshold+
      (ordinaryThreshold+cut)+(threshold+cut)+n/10000≤n/50
    simpa only [List.length_append] using net
  obtain ⟨S,inv⟩ := Z.ordinary_whole_phase K own A.settled.unique fringe
    (A.row_stock H available rowGeom) rowEnds cross ordinaryThreshold (threshold+cut) ordinaryPos
    A.settled.safe_cap many host thin I0 eRoom nRoom big room
  exact ⟨K,S,inv,fun i _ h => A.ordinary_seed_high (plan i) lane h⟩

end BHPT.SmallCore.Regular.Layout
