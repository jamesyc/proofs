module
public import BHPT.AtomAnchorTotalCharge
public import BHPT.AtomAnchorRunPolicy

@[expose] public section

namespace BHPT.AtomPrep

open PinMerge Coins Nibble PinColor
variable {g K v c : Nat} {F : Family g} {D : AtomDecomposition F K}

namespace FamilyAnchorState.NativeAnchorState

def ShortReady {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : NativeAnchorState D v O E) (H : List (HubPlacement v g)) (r pair cap b : Nat) : Prop :=
  A.Priced b ∧ A.cur.GuestFar ∧ A.cur.FixedFar ∧ A.cur.S.fixedHubs=H ∧
    A.cur.S.radius=r ∧ A.cur.S.pairCap=pair ∧ A.cur.S.hostCap=cap

theorem ShortReady.step {O : Fin g→List (Fin v)} {E : List (Edge v)} {A : NativeAnchorState D v O E}
    {H : List (HubPlacement v g)} {r pair cap b : Nat} (S : A.ShortReady H r pair cap b)
    (good : D.Sound) (i : Fin g) {hk p} (R : A.cur.AnchorRow i hk p)
    (u : Fin v) (m : 0<R.mass u)
    (charge : R.charge=anchorCharge D i ((D i).current (A.cur.A i).1 hk)) (size : R.charge≤b) :
    (A.next good i R u m).ShortReady H r pair cap b := by
  exact ⟨S.1.advance good i R u m charge size,A.cur.guest_far_advance good S.2.1 i (R.paid u m).val,
    A.cur.fixed_far_advance good S.2.2.1 i (R.paid u m).val,S.2.2.2⟩

end FamilyAnchorState.NativeAnchorState

namespace PinMerge

/-- The native paid run is generated from one bank and one observed
finite color catalogue. Every chronological prefix enjoys the same
quantified bound because its original anchor and physical charge
ledgers are updated, not assumed. -/
theorem NativeAnchorPaint.run_short (P : NativeAnchorPaint v g c)
    (H : List (HubPlacement v g)) (B : NativeBank v g) (named : B.named (rosterHome H))
    (n d : Nat) (s : Rat) (keep : NativePort v g→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool) (σ : ColorAddress (NativePort v g) c→Bool)
    (hosts : Fin g→List (Fin v)) (edges : List (Edge v))
    (Mpin : HubPlacement v g→Fin v→Bool) (O : ActualHubAllocation H Mpin)
    (prov : ∀ h j,∃ q∈nativeHubSelectedCopies B n d keep ω h.val,
      O.assigned h j=B.fiberName (rosterHome H) named n keep q)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (A : FamilyAnchorState.NativeAnchorState D v (fun i => hosts i++O.paidSites i) (edges++O.physicalEdges))
    (good : D.Sound) (meeting : ∀ i,(D i).MeetingOlder) (z : Fin v)
    (r radius pair cap b Δ pairB hostB sSlot sEdge : Nat)
    (ht : 2*r≤radius) (pair0 : 0<pair) (cap0 : 0<cap)
    (start : A.ShortReady H radius pair cap b)
    (deg : ∀ x,(rosterIncidence H x).length≤Δ)
    (pairRoom : cap+b≤pairB*pair)
    (mass : Series (fun i => 2*(D i).linkCount+(D i).newOrder.length)≤hostB*cap)
    (newCharge : ∀ i,∀ u∈(D i).newOrder,FamilyAnchorState.anchorCharge D i u≤b)
    (C a δ ε : Rat) (C1 : 1≤C) (a0 : 0<a) (cost : a⁻¹≤C)
    (base : ∀ y,0≤P.base y ∧ P.base y≤C) (baseNorm : anchorSum P.base=(v:Rat))
    (slot : ∀ i y,(P.blockSkeleton hosts edges).staticSlot i y=true→a≤(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (link : ∀ e,(P.blockSkeleton hosts edges).staticEdge e=true→a≤(P.stock (physicalPort e)).wanted P.directColor)
    (slotLoss : ∀ i,anchorReject ((P.blockSkeleton hosts edges).staticSlot i)≤sSlot)
    (edgeLoss : ∀ x,anchorReject ((P.blockSkeleton hosts edges).queryEdge x)≤sEdge)
    (sparse : (δ+((sSlot+2*sEdge:Nat):Rat)*C/(v:Rat))*(v:Rat)≤ε*(v:Rat))
    (fit : ∀ i, ε*(v:Rat)+(((D i).newOrder.length+((D i).skeleton.length+7)*(Δ+1)^radius+
      2*pairB+2*(cap+b)+hostB:Nat):Rat)*C^4≤(v:Rat)/2)
    (R0 : 0≤C^5/(v:Rat)) :
    let Q := (P.blockSkeleton hosts edges).withInverseDensities
    let W := fixedQueryWindow (hubIncidence (rosterHome H)) r
    let st := fun u => B.portState n d keep u ω
    ∀ (room : ∀ i D x,Box (Q.queryCoeff (Q.unitInk W i D) i D x) (C^5/(v:Rat)))
    (_sample : ∀ J∈Q.queryMenu z W (Q.unitInk W) (C^5/(v:Rat)) R0 room,
      Box (scoreOf (J.colorRows P.stock st) σ-J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ),
    ∃ R : FamilyAnchorState.NativeAnchorRun good (2*C^4/(v:Rat)) A A.cur.todo,
      R.Consistent (fun X => X.ShortReady H radius pair cap b) (fun X i h row =>
        row.tags=Q.tags st σ ∧ row.charge=FamilyAnchorState.anchorCharge D i ((D i).current (X.cur.A i).1 h)) := by
  intro Q W st room sample
  let Inv := fun X : FamilyAnchorState.NativeAnchorState D v (fun i => hosts i++O.paidSites i) (edges++O.physicalEdges) =>
    X.ShortReady H radius pair cap b
  let P' := P.blockSkeleton hosts edges
  have bound := P'.inverse_tag_room st σ a C a0 C1 cost base slot link
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have V0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have C0 : 0≤C := by grind
  apply FamilyAnchorState.NativeAnchorRun.produce_consistent good Inv _ _ A.cur.todo A start A.cur.todo_balanced
  intro X hx i hk
  let L := (X.cur.A i).2.directLabels hk
  have ll : L.length≤2 := by
    have t := (good i).earlierSmall ((D i).current (X.cur.A i).1 hk)
    simp only [AnchorTopology.earlier,List.length_append] at t
    change (((D i).direct ((D i).current (X.cur.A i).1 hk)).map (X.cur.A i).2.label).length≤2
    rw [List.length_map]
    omega
  obtain ⟨priced,guestFar,fixedFar,rosterOK,radiusOK,pairOK,hostOK⟩ := hx
  have close := X.cur.current_fixed_query good meeting guestFar fixedFar i hk r (radiusOK.symm ▸ ht)
  rw [rosterOK] at close
  have none : anchorReject (W i L)=0 := zero_window_loss close
  have den := Q.static_reject_bound (W i L) i L sSlot sEdge (slotLoss i) (fun x _ => edgeLoss x)
  have dle : anchorReject (Q.queryLegal (W i L) i L)≤sSlot+2*sEdge := by
    rw [none,Nat.zero_add] at den
    exact Nat.le_trans den (Nat.add_le_add_left (Nat.mul_le_mul_right _ ll) _)
  have inv0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have dcost := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr dle) C0) inv0
  have sOK : (δ+(anchorReject (Q.queryLegal (W i L) i L):Rat)*C/(v:Rat))*(v:Rat)+
      (anchorReject (W i L):Rat)*C^4≤ε*(v:Rat) := by
    rw [none,Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_add_le Rat.le_refl dcost) V0) sparse
  have linked x := (priced.raw_degrees good x).1
  have physical x := (priced.raw_degrees good x).2
  have guard := X.cur.full_guard_bound good i hk Δ pairB (cap+b) hostB
    (fun x => by rw [rosterOK]; exact deg x) (by rw [pairOK]; exact pair0) (by rw [hostOK]; exact cap0)
    (fun x => Nat.le_trans (linked x) (by simpa only [pairOK,hostOK] using pairRoom))
    (fun x => by simpa only [hostOK] using physical x)
    (Nat.le_trans (X.cur.total_anchor_charge_le good priced.stocks) (by rw [hostOK]; exact mass))
  rw [radiusOK] at guard
  have FOK := Rat.le_trans (rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr guard) (Rat.pow_nonneg C0))) (fit i)
  let price := FamilyAnchorState.anchorCharge D i ((D i).current (X.cur.A i).1 hk)
  let row := P.prepared_short_family_row H B named n d s keep ω σ hosts edges Mpin O prov vac prot
    X.cur good i hk z W C _ δ ε R0 price room
    (fun y yes => by have t := slot i y (NativeAnchorPaint.query_legal_parts yes).2.1; grind)
    (fun y yes x m ne => by
      obtain ⟨n',h⟩ := (NativeAnchorPaint.query_legal_parts yes).2.2 x m
      have rate := link (Edge.ofDistinct x y n') h
      change 0 < (P.stock (physicalPort (Edge.ofDistinct x y n'))).wanted P.directColor
      grind)
    bound baseNorm sample sOK FOK
  have ready : X.ShortReady H radius pair cap b :=
    ⟨priced,guestFar,fixedFar,rosterOK,radiusOK,pairOK,hostOK⟩
  refine ⟨row,⟨rfl,rfl⟩,fun y m => ready.step good i row y m rfl ?_⟩
  exact newCharge i _ (List.getElem_mem hk)

end PinMerge
end BHPT.AtomPrep
