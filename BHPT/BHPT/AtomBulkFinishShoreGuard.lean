module
public import BHPT.AtomBulkFinishShoreLemma

@[expose] public section

/-! # The unweighted denominator and the real charged next row
under the two shore rates.  The query forecast is against those
same rates on the same bank.  Existing actual paid receipt and
chronology theorems are used unchanged. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {g K v c : Nat} {F : Family g} {D : AtomDecomposition F K}

theorem NativeAnchorPaint.prepared_short_denominator_shore (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (sA sB : Rat) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (i : Fin g) (L : List (Fin v)) (C M δ : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff (P.withInverseDensities.unitInk W i L) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancyShore B n sA sB u)
    (prot : ∀ u,(P.stock u).protMass=1-shoreKeep sA sB u)
    (slotPos : ∀ y,P.queryLegal (W i L) i L y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal (W i L) i L y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (bounded : (P.withInverseDensities.tags st σ).Bounded C) (two : L.length≤2)
    (baseNorm : anchorSum P.base=(v:Rat))
    (sample : let J := P.withInverseDensities.queryForecast z (W i L) (P.withInverseDensities.unitInk W i L) i L M M0 room
      Box (scoreOf (J.colorRows P.stock st) σ-
        J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)) δ) :
    Box (anchorSum ((P.withInverseDensities.tags st σ).raw i L)-(v:Rat))
      ((δ+(anchorReject (P.queryLegal (W i L) i L):Rat)*C/(v:Rat))*(v:Rat)+(anchorReject (W i L):Rat)*C^4) := by
  let Q := P.withInverseDensities
  let J := Q.queryForecast z (W i L) (Q.unitInk W i L) i L M M0 room
  let pred := J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)
  let F := (Q.tags st σ).raw i L
  let N := (v:Rat)
  let E := (anchorReject (P.queryLegal (W i L) i L):Rat)*C/N
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have N0 : 0<N := Rat.natCast_pos.mpr v0
  have l3 : L.length≤3 := by omega
  have r := P.short_predicted_mean_shore W (fun _ _ _ => 1) z i L l3 M M0 room B n sA sB vac prot slotPos edgePos
  simp only [Rat.mul_one] at r
  change pred=anchorSum (anchorNum P.base (P.queryLegal (W i L) i L))/N at r
  have mean : Box (pred-1) E := by
    rw [r]
    exact norm_masked_anchor_mean P.base (P.queryLegal (W i L) i L) C v0 bounded.base baseNorm
  have ss : Box (scoreOf (J.colorRows P.stock st) σ-pred) δ := sample
  have raw := Q.short_raw_score W (fun _ _ _ => 1) z i L l3 M M0 room st σ
  simp only [Rat.mul_one] at raw
  change scoreOf (J.colorRows P.stock st) σ=anchorSum (anchorNum F (W i L))/N at raw
  rw [raw] at ss
  have col := ss.add mean
  change Box (anchorSum (anchorNum F (W i L))/N-pred+(pred-1)) (δ+E) at col
  have con : anchorSum (anchorNum F (W i L))/N-pred+(pred-1)=anchorSum (anchorNum F (W i L))/N-1 := by grind
  rw [con] at col
  have scale := col.mul (show Box N N from ⟨by grind,Rat.le_refl⟩)
  have eq : (anchorSum (anchorNum F (W i L))/N-1)*N=anchorSum (anchorNum F (W i L))-N := by
    have h := Rat.div_mul_cancel (a := anchorSum (anchorNum F (W i L))) (Rat.ne_of_gt N0)
    grind
  rw [eq] at scale
  have other := anchor_reject_cost F (W i L) (C^4) ((Q.tags st σ).raw_interval bounded i L two)
  have spl := anchor_numerator_split F (W i L)
  change Box (anchorSum F-N) ((δ+E)*N+(anchorReject (W i L):Rat)*C^4)
  exact ⟨by have m := scale.1; have k := other.1; have l := other.2; grind,
    by have m := scale.2; have l := other.2; grind⟩


/-- Actual next paid row from the finite measured short-word
catalogue. The charge is the original current anchor's charge
so chronological sparse-tail tests can use the same copy. -/
noncomputable def NativeAnchorPaint.prepared_short_family_row_shore (P : NativeAnchorPaint v g c)
    (H : List (HubPlacement v g)) (B : NativeBank v g) (named : B.named (rosterHome H))
    (n d : Nat) (sA sB : Rat) (keep : NativePort v g→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool) (σ : ColorAddress (NativePort v g) c→Bool)
    (hosts : Fin g→List (Fin v)) (edges : List (Edge v))
    (Mpin : HubPlacement v g→Fin v→Bool) (O : ActualHubAllocation H Mpin)
    (prov : ∀ h j,∃ q∈nativeHubSelectedCopies B n d keep ω h.val,
      O.assigned h j=B.fiberName (rosterHome H) named n keep q)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancyShore B n sA sB u)
    (prot : ∀ u,(P.stock u).protMass=1-shoreKeep sA sB u)
    (A : FamilyAnchorState D v (fun i => hosts i++O.paidSites i) (edges++O.physicalEdges))
    (good : D.Sound) (i : Fin g) (hk : (A.A i).1<(D i).newOrder.length) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (C R δ ε : Rat) (R0 : 0≤R) (charge : Nat)
    : let Q := (P.blockSkeleton hosts edges).withInverseDensities
      let L := (A.A i).2.directLabels hk
      let N := (A.A i).2.predecessorGuard hk
      let E := (A.A i).2.earlierLabels hk
      let st := fun u => B.portState n d keep u ω
      let tag := Q.tags st σ
      ∀ (room : ∀ j S y,Box (Q.queryCoeff (Q.unitInk W j S) j S y) R)
    (_positiveSlot : ∀ y,Q.queryLegal (W i L) i L y=true→
      0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (_positiveEdge : ∀ y,Q.queryLegal (W i L) i L y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (_bounded : tag.Bounded C) (_baseNorm : anchorSum P.base=(v:Rat))
    (_sample : ∀ J∈Q.queryMenu z W (Q.unitInk W) R R0 room,
      Box (scoreOf (J.colorRows P.stock st) σ-
        J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)) δ)
    (_sparse : (δ+(anchorReject (Q.queryLegal (W i L) i L):Rat)*C/(v:Rat))*(v:Rat)+
        (anchorReject (W i L):Rat)*C^4≤ε*(v:Rat))
    (_fits : ε*(v:Rat)+((A.S.targets i N E L).length:Rat)*C^4≤(v:Rat)/2),
    A.AnchorRow i hk (2*C^4/(v:Rat)) := by
  intro Q L N E st tag room positiveSlot positiveEdge bounded baseNorm sample sparse fits
  have h := (good i).earlierSmall ((D i).current (A.A i).1 hk)
  have ll : L.length≤2 := by
    simp only [AnchorTopology.earlier,List.length_append] at h
    change (((D i).direct ((D i).current (A.A i).1 hk)).map (A.A i).2.label).length≤2
    rw [List.length_map]
    omega
  have hit := Q.query_mem z W (Q.unitInk W) R R0 room i L (by omega)
  have obs := sample _ hit
  let P' := P.blockSkeleton hosts edges
  have full' := P'.prepared_short_denominator_shore B n sA sB z W i L C R δ R0 (room i L)
    vac prot positiveSlot positiveEdge st σ bounded ll baseNorm obs
  have full : Box (anchorSum (tag.raw i L)-(v:Rat)) (ε*(v:Rat)) :=
    ⟨Rat.le_trans (Rat.neg_le_neg sparse) full'.1,Rat.le_trans full'.2 sparse⟩
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have shade := P.withInverseDensities.block_paid_prior H B named n d keep ω σ hosts edges Mpin O prov
  have z₁ : ∀ y∈hosts i++O.paidSites i,tag.slot i y=0 := shade.1 i
  have z₂ : ∀ x∈L,∀ y,∀ e : x≠y,Edge.ofDistinct x y e∈edges++O.physicalEdges→tag.direct x y=0 :=
    fun x _ => shade.2 x
  exact A.all_positive_receipts good i hk tag C ε bounded v0 full fits z₁ z₂ charge

end BHPT.AtomPrep.PinMerge
