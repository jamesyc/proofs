module
public import BHPT.AtomAnchorMeeting
public import BHPT.AtomAnchorPrepared

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c K k : Nat} {T : Tree}

/-- One true upstream splice. All eligible new-anchor conditional
rows are in the pre-sampled menu; the current row is selected by
its literal old/new predecessor labels. Neither a successful
conditional normalization nor an unchecked collision predicate is
accepted as a premise. Only measured/certified budgets remain. -/
theorem NativeAnchorPaint.place_one_prepared (P : NativeAnchorPaint v g c)
    (H : List (HubPlacement v g)) (B : NativeBank v g) (named : B.named (rosterHome H))
    (n d : Nat) (s : Rat) (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (σ : ColorAddress (NativePort v g) c→Bool) (hosts : Fin g→List (Fin v)) (edges : List (Edge v))
    (Mpin : HubPlacement v g→Fin v→Bool) (O : ActualHubAllocation H Mpin)
    (prov : ∀ h j,∃ q∈nativeHubSelectedCopies B n d keep ω h.val,
      O.assigned h j=B.fiberName (rosterHome H) named n keep q)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    {D : AnchorTopology T K} (A : AnchorPrefix D k v) (good : D.Sound) (hk : k<D.newOrder.length)
    (S : AnchorGuardStock v g) (i : Fin g) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (C R δ ε : Rat) (R0 : 0≤R) (charge : Nat)
    : let Q := (P.blockSkeleton hosts edges).withInverseDensities
      let L := A.directLabels hk
      let N := A.predecessorGuard hk
      let E := A.earlierLabels hk
      let st := fun u => B.portState n d keep u ω
      let tag := Q.tags st σ
      ∀ (room : ∀ i D y,Box (Q.queryCoeff (fun _ => 1) i D y) R)
    (_positiveSlot : ∀ y,Q.queryLegal (W i L) i L y=true→
      0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (_positiveEdge : ∀ y,Q.queryLegal (W i L) i L y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (_bounded : tag.Bounded C) (_baseNorm : anchorSum P.base=(v:Rat))
    (_sample : ∀ J∈Q.queryMenu z W (fun _ _ _ => 1) R R0 room,
      Box (scoreOf (J.colorRows P.stock st) σ-
        J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ)
    (_sparse : (δ+(anchorReject (Q.queryLegal (W i L) i L):Rat)*C/(v:Rat))*(v:Rat)+
        (anchorReject (W i L):Rat)*C^4≤ε*(v:Rat))
    (_fits : ε*(v:Rat)+((S.targets i N E L).length:Rat)*C^4≤(v:Rat)/2)
    (_slotNo : ((hosts i++O.paidSites i)++S.newSlots i).Nodup)
    (_edgeNo : ((edges++O.physicalEdges)++S.liveDirect).Nodup)
    (_oldCover : ∀ x∈D.old,A.label x∈hosts i++O.paidSites i)
    (_newCover : ∀ x∈D.newOrder.take k,A.label x∈S.newSlots i)
    (_cap : ∀ x y,labelMultiplicity (oldNeighbors S.allLinks x) y≤S.pairCap),
    Nonempty (OriginalAnchorReceipt A S i tag hk (hosts i++O.paidSites i) (edges++O.physicalEdges) charge) := by
  intro Q L N E st tag room positiveSlot positiveEdge bounded baseNorm sample sparse fits slotNo edgeNo oldCover newCover cap
  have h := good.earlierSmall (D.current k hk)
  have ll : L.length≤2 := by
    simp only [AnchorTopology.earlier,List.length_append] at h
    change ((D.direct (D.current k hk)).map A.label).length≤2
    rw [List.length_map]
    omega
  have fit3 : L.length≤3 := by omega
  have hit := Q.query_mem z W (fun _ _ _ => 1) R R0 room i L fit3
  have obs := sample _ hit
  let P' := P.blockSkeleton hosts edges
  have full' := P'.prepared_denominator B n s z (W i L) i L C R δ R0 (room i L)
    vac prot positiveSlot positiveEdge st σ bounded ll baseNorm obs
  have full : Box (anchorSum (tag.raw i L)-(v:Rat)) (ε*(v:Rat)) :=
    ⟨Rat.le_trans (Rat.neg_le_neg sparse) full'.1,Rat.le_trans full'.2 sparse⟩
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have shade := P.withInverseDensities.block_paid_prior H B named n d keep ω σ hosts edges Mpin O prov
  have z₁ : ∀ y∈hosts i++O.paidSites i,tag.slot i y=0 := shade.1 i
  have z₂ : ∀ x∈L,∀ y,∀ e : x≠y,Edge.ofDistinct x y e∈edges++O.physicalEdges→tag.direct x y=0 :=
    fun x _ => shade.2 x
  exact A.choose_next_original S i tag good hk v0 C ε bounded full fits _ _
    z₁ z₂ oldCover newCover slotNo edgeNo cap charge

end BHPT.AtomPrep.PinMerge
