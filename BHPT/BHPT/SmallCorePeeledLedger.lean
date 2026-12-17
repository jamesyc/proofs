module
public import BHPT.SmallCorePeeledGroups
public import BHPT.SmallCorePeeledRates

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ClosedTransfers
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (r : RosterSource F G)

set_option maxHeartbeats 800000 in
/-- Turn exact real original exceptional frames into the one canonical
debris handoff shared by the peeled, small and large schedules. This
is an occurrence-preserving conversion, not a new placement. -/
theorem debris_of_frames {d k : Nat}
    (frames : List (OriginalFrame Z.exceptionalFamily)) (E : List (Edge (m+1+p)))
    (H : Graph (m+1+p)) (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (ids : (frames.map Sigma.fst).Perm Z.exceptionActive)
    (billExact : E.Perm (frames.flatMap bill))
    (panel : ∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) E).edges↔e∈H.edges)
    (rows : PassiveRows H p)
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k)
    (sites : ∀ f∈frames,f.2.frameSite Z.outerLabels)
    (siteCap : ∀ y∈Z.outerLabels,(∀ f∈frames,f.2.pending.length≤k) →
      mass frames (fun t => t.2.waitAt y)≤k)
    (donorCap : ∀ y∈Z.restLabels,DonorLoad n d (mass frames (fun t => t.2.waitAt y))) :
    Nonempty (Z.DebrisLedger r d k) := by
  have outside (f : OriginalFrame Z.exceptionalFamily) (fm : f∈frames) : f.1∈Z.exceptionActive :=
    ids.mem_iff.mp (List.mem_map_of_mem fm)
  let O := frames.attach.map (fun f => Z.peeledGroup r f.val (outside f.val f.property))
  have row (f : LeafGroup F (m+1+p)) (fm : f∈O) :
      ∃ t : {a // a∈frames},f=Z.peeledGroup r t.val (outside t.val t.property) := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp fm
    exact ⟨t,rfl⟩
  have pendingCap (t : OriginalFrame Z.exceptionalFamily) (tm : t∈frames) :
      t.2.pending.length≤k := by
    let f := Z.peeledGroup r t (outside t tm)
    have h := f.pending_and_old
    have c := sizes t.1 (outside t tm)
    change (bill t).length+(t.2.pending.map (t.2.placed.image ∘ t.2.parent)).length=(Z.exceptionalFamily t.1).size at h
    rw [List.length_map] at h
    omega
  have waits (y : Fin (m+1+p)) : Front.loadAt O y=mass frames (fun t => t.2.waitAt y) := by
    unfold Front.loadAt mass O
    rw [List.map_map]
    have h : frames.attach.map (fun t => ((Z.peeledGroup r t.val (outside t.val t.property)).atTail y).length)=
        frames.attach.map (fun t => t.val.2.waitAt y) :=
      List.map_congr_left (fun t _ => Z.peeledGroup_wait r t.val _ y)
    change (frames.attach.map (fun t => ((Z.peeledGroup r t.val (outside t.val t.property)).atTail y).length)).sum=_
    rw [h]
    have q : frames.attach.map (fun t => t.val.2.waitAt y)=
        frames.map (fun t => t.2.waitAt y) := by
      calc
        _ = (frames.attach.map Subtype.val).map (fun t => t.2.waitAt y) := List.map_map.symm
        _ = _ := by rw [List.attach_map_subtype_val]
    rw [q]
  have names : (O.flatMap LeafGroup.ids).Perm (Z.roster.debris.flatMap r.bin) := by
    let lookup (x : Fin (m+1+p)) : List (Fin g) :=
      if hx : x∈Z.exceptionActive then r.bin (Z.debrisIndex x hx) else []
    have a : O.flatMap LeafGroup.ids=(frames.map Sigma.fst).flatMap lookup := by
      unfold O
      rw [List.flatMap_map,List.flatMap_map]
      calc
        _ = frames.attach.flatMap (fun t => lookup t.val.1) := by
          rw [List.flatMap_def,List.flatMap_def]
          apply congrArg List.flatten
          apply List.map_congr_left
          intro t _
          simp [lookup,outside _ t.property,peeledGroup]
        _ = (frames.attach.map Subtype.val).flatMap (fun t => lookup t.1) :=
          (List.flatMap_map Subtype.val (fun t : OriginalFrame Z.exceptionalFamily => lookup t.1) frames.attach).symm
        _ = _ := by rw [List.attach_map_subtype_val]
    have z : ∀ i∈Z.roster.debris,lookup (activeHost p i)=r.bin i := by
      intro i im
      have h : activeHost p i∈Z.exceptionActive := List.mem_map_of_mem im
      have val : (activeHost p (Z.debrisIndex (activeHost p i) h)).val=(activeHost p i).val :=
        congrArg (fun t : Fin (m+1+p) => t.val) (Z.debrisIndex_for _ h).2
      have q : Z.debrisIndex (activeHost p i) h=i := Fin.ext val
      simp [lookup,h,q]
    rw [a]
    apply List.Perm.trans (List.Perm.flatMap_right lookup ids)
    change ((Z.roster.debris.map (activeHost p)).flatMap lookup).Perm _
    rw [List.flatMap_map]
    have zz : Z.roster.debris.flatMap (fun i => lookup (activeHost p i))=Z.roster.debris.flatMap r.bin :=
      by
        rw [List.flatMap_def,List.flatMap_def]
        exact congrArg List.flatten (List.map_congr_left z)
    rw [zz]
  have old : (E.map Subtype.val).Perm ((O.flatMap LeafGroup.old).map Subtype.val) := by
    have q : O.flatMap LeafGroup.old=frames.flatMap bill := by
      unfold O
      rw [List.flatMap_map]
      change frames.attach.flatMap (fun t => bill t.val)=_
      calc
        _ = (frames.attach.map Subtype.val).flatMap bill := (List.flatMap_map Subtype.val bill _).symm
        _ = _ := by rw [List.attach_map_subtype_val]
    rw [q]
    exact billExact.map _
  refine ⟨⟨O,E,H,run,panel,rows,names,old,?_⟩⟩
  constructor
  · intro f fm y ym
    obtain ⟨t,rfl⟩ := row f fm
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp ym
    exact sites t.val t.property u um
  · intro f fm
    obtain ⟨t,rfl⟩ := row f fm
    exact pendingCap t.val t.property
  · intro y ym
    rw [waits]
    exact siteCap y ym pendingCap
  · intro y ym
    rw [waits]
    exact donorCap y ym

set_option maxHeartbeats 800000 in
/-- If the maximal peel eliminates all exceptional owners, its
original physical receipt already closes the debris side of the
construction. No assisted, heavy or spread initializer is needed. -/
theorem peeled_debris {S₀ E : List (Edge (m+1+p))} {d b k τ : Nat}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive [] S₀)
    (largest : S.Largest) (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (exactPeel : E.Perm S₀)
    (positive : 0<τ) (widthPos : 0<width n R) (smallCore : b≤width n R)
    (room : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (leafBudget : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100))
    (capSite : τ+k/2≤k) (capDonor : DonorLoad n d (τ+k/2))
    (sizes : ∀ x∈Z.exceptionActive,2≤(Z.exceptionalFamily x).size ∧
      (Z.exceptionalFamily x).size≤k ∧ (Z.exceptionalFamily x).coreLabels.length≤b ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤b) :
    Nonempty (Z.DebrisLedger r d k) := by
  obtain ⟨rate,bc,kc,tc,width,degree,tips⟩ := Z.peel_rates b k τ positive widthPos smallCore room leafBudget
  have nd := (List.nodup_append.mp Z.exception_separate).1
  have sep (x) (xm : x∈Z.exceptionActive) :
      2≤(Z.exceptionalFamily x).size ∧ (Z.exceptionalFamily x).size≤rate.leafCap ∧
      (Z.exceptionalFamily x).coreLabels.length≤rate.coreCap ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤rate.coreCap := by
    simpa only [kc,bc] using sizes x xm
  obtain ⟨seed⟩ := Z.peel_meter_seed S run exactPeel width degree tips
  obtain ⟨out⟩ := Z.march_peeled rate S largest nd (fun _ h => h) sep [] seed
  have ids : (out.frames.map Sigma.fst).Perm Z.exceptionActive := by
    rw [out.ids]
    simpa only [List.append_nil] using S.removed_partition (List.nodup_append.mp nd).1
  have donor (y) (yw : y∈Z.restLabels) : mass out.frames (fun t => t.2.waitAt y)≤τ+k/2 := by
    have h := out.waits y yw
    have l := out.meter.load y
    rw [kc,tc] at l
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h) l
  have panel (e : Edge (m+1+p)) :
      e∈(debitForest (cliqueZone Z.exceptionAndPassive) (E++out.added)).edges ↔
        e∈(cliqueZone Z.exceptionPassive).edges := by
    change e∈(debitForest (cliqueZone Z.exceptionalLabels) (E++out.added)).edges ↔ _
    have exact := S.residual_edges nd e
    rw [List.nil_append] at exact
    rw [←exact,mem_debitForest,mem_debitForest,List.mem_append,exactPeel.mem_iff]
    exact ⟨fun h => ⟨h.1,fun g => h.2 (.inl g)⟩,
      fun h => ⟨h.1,fun g => g.elim h.2 (fun em => out.addedOuter _ em (clique_iff_onPanel.mp h.1))⟩⟩
  obtain ⟨rows⟩ := Z.native_passive_clique_rows
  apply Z.debris_of_frames r out.frames (E++out.added) (cliqueZone Z.exceptionPassive) out.meter.real
    ids ((exactPeel.append_right _).trans out.old) panel rows
    (fun x h => (sizes x h).2.1) out.frameSites
  · intro y _ pendingCap
    by_cases yw : y∈Z.restLabels
    · exact Nat.le_trans (donor y yw) capSite
    exact Z.one_wait_per_owner out.frames (ids.nodup_iff.mpr (List.nodup_append.mp nd).1)
      k pendingCap out.onlyOwner y yw
  · intro y yw
    have step := Nat.mul_le_mul_left (10*d) (donor y yw)
    unfold DonorLoad at capDonor ⊢
    exact Nat.le_trans (Nat.add_le_add_right step _) capDonor

end BHPT.SmallCore.Regular.Layout
