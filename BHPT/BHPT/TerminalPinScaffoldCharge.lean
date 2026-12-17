module
public import BHPT.TerminalPinMargin
public import BHPT.AtomDecompAZmask

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble
variable {v : Nat}

theorem old_neighbor_name (x : Fin v) (e : Edge v) {z : Fin v}
    (h : (if x=e.low then some e.high else if x=e.high then some e.low else none)=some z) :
    ∃ ne : x≠z, Edge.ofDistinct x z ne=e := by
  split at h
  next low =>
    have hi := Option.some.inj h
    subst x; subst z
    exact ⟨e.low_ne_high,Edge.canonical_low_high e⟩
  next lo =>
    split at h
    next hi =>
      have h' := Option.some.inj h
      subst x; subst z
      exact ⟨e.low_ne_high.symm,Edge.canonical_high_low e⟩
    next nh => cases h

theorem old_neighbors_of_nodup (L : List (Edge v)) (nd : L.Nodup) (x : Fin v) :
    (oldNeighbors L x).Nodup := by
  unfold oldNeighbors
  apply nd.filterMap
  intro e f ne y hy z hz same
  subst z
  obtain ⟨h,e'⟩ := old_neighbor_name x e hy
  obtain ⟨h',f'⟩ := old_neighbor_name x f hz
  exact ne (e'.symm.trans f')
end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge TerminalMoments
variable {g v K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (A : U.Scaffold v)

theorem physical_skeleton_degree (s : Nat) (row : ∀ i,(U i).skeleton.length≤s) (y : Fin v) :
    (oldNeighbors A.skeletonEdges y).length≤A.columnCap*s := by
  let X := A.occupiedBy y
  have h : (oldNeighbors A.skeletonEdges y) ⊆ X.flatMap A.occupied := by
    intro z hz
    obtain ⟨e,he,ends⟩ := List.mem_filterMap.mp hz
    obtain ⟨ne,ed⟩ := old_neighbor_name y e ends
    obtain ⟨⟨o,x⟩,m,xe⟩ := List.mem_map.mp he
    change x=e at xe
    subst x
    obtain ⟨a,_,ae⟩ := List.mem_map.mp m
    have p := (A.skeleton_source_mem.mp a.property)
    let i := a.val.1
    have eq := A.skeleton_install_name a
    have phys : A.skeletonInstall a=e := congrArg Prod.snd ae
    rw [phys,←ed,Leaf.name_ofDistinct] at eq
    have L : A.label i a.val.2.low∈A.occupied i := List.mem_map.mpr ⟨_,p.2.1,rfl⟩
    have R : A.label i a.val.2.high∈A.occupied i := List.mem_map.mpr ⟨_,p.2.2,rfl⟩
    rcases Leaf.sorted_name_inj eq with ⟨h,k⟩|⟨h,k⟩
    · exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,
        decide_eq_true (h.symm ▸ L)⟩,k.symm ▸ R⟩
    · exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,
        decide_eq_true (h.symm ▸ R)⟩,k.symm ▸ L⟩
  have B := (old_neighbors_of_nodup A.skeletonEdges A.skeleton_edges_nd y).length_le_of_subset h
  have bill := flatMap_length_bound X A.occupied s (fun i _ => by
    simpa only [occupied,List.length_map] using row i)
  exact Nat.le_trans B (Nat.le_trans bill (Nat.mul_le_mul_right s (A.occupied_at y)))

/-- The old-edge and occupied-guest components in the literal
column guard come directly from the realized skeleton run. -/
theorem pin_guard_geometry (s Q : Nat)
    (row : ∀ i,(U i).skeleton.length≤s) (upper : A.columnCap*max 1 s≤Q) :
    (∀ y,(oldNeighbors A.skeletonEdges y).length≤Q) ∧
    ∀ y,(PinColumnGuard.skeletonRows A.occupied y).length≤Q := by
  refine ⟨fun y=>Nat.le_trans (A.physical_skeleton_degree s row y)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) upper),?_⟩
  intro y
  apply Nat.le_trans (A.occupied_at y)
  have t := Nat.mul_le_mul_left A.columnCap (Nat.le_max_left 1 s)
  rw [Nat.mul_one] at t
  exact Nat.le_trans t upper

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v c K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (X : U.Scaffold v) {P : BulkPaint v g c}

private theorem one_hub_load {H : List (HubPlacement v g)} {h : HubPlacement v g} (m : h∈H) :
    h.pins≤hostPinLoad H h.site := by
  unfold hostPinLoad
  have q : h.pins∈H.map (fun x=>if x.site=h.site then x.pins else 0) :=
    List.mem_map.mpr ⟨h,m,by simp⟩
  clear m
  generalize H.map (fun x => if x.site = h.site then x.pins else 0) = B at q ⊢
  induction B with
  | nil => simp at q
  | cons i B ih =>
    rcases List.mem_cons.mp q with eq|rem
    · subst i; simp
    · have le := ih rem
      simp only [List.sum_cons]
      omega

/-- End of the incoming-pin lane, on the literal scaffold and the
same observed pre-pin tape. No assumed drift, exponentiated product,
ideal column cap, old-edge column cap or eligible-bank denominator
estimate is used here. The ordinary/printed lanes use this lower
physical debit and the very same paid selection. -/
theorem choose_calibrated_pin_degree {β : Type} (A : BulkHubOffer P X.hub)
    (D L C j J sz : Nat) (C0 : 0<C) (hosts : g≤2*v)
    (degree : ∀ a,(rosterIncidence X.hub a).length≤D) (tag : Fin c)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (quota : ∀ h∈X.hub,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (Z : List (Fin v)) (r : Nat) (mask : A.mask=X.actualPinPool Z r)
    (M p ζ δ e ε : Rat) (M0 : 0≤M) (p0 : 0<p) (p1 : p≤1)
    (ζ0 : 0<ζ) (ζ1 : ζ≤1) (δ0 : 0≤δ) (ds : δ≤ζ/8) (e0 : 0≤e) (es : e≤ζ/8)
    (ε0 : 0<ε) (keep : P.keepRate=fun _=>p) (s : P.bank.scale=inflation p ζ)
    (bounds : ∀ x y,Box (A.profile x y) M) (up : A.upper≤M)
    (room : ∀ y,hostPinLoad X.hub y≤v) (low : ∀ h∈X.hub,v≤L*h.pins)
    (bits : (L:Rat)≤ζ/4*((2^P.rounds:Nat):Rat))
    (rows : ∀ i,(U i).skeleton.length≤sz)
    (poly : let z := C*(v.log2.log2+1)^j
      D+1≤2^z ∧ r≤z ∧ Z.length*D≤2^z ∧ X.columnCap*max 1 sz≤2^z)
    (large : incomingProofCutoff C j D J M ζ ε≤v)
    (fee : ζ*(M+1+M/(4*(p*p)))≤ε)
    (obs : ∀ y,let q := A.incomingColumn D degree tag y
      Box (scoreOf (q.late P d k ω) σ-q.Estimate P) (3*δ+q.cost P*e))
    (ceiling : ∀ h∈X.hub,((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)≤(1+2*ζ)*(h.pins:Rat))
    (T : List β) (test : β→List (List (A.frozen d k ω quota).Copy)→Bool)
    (size : T.length+v≤v^J)
    (rare : ∀ t∈T,PinSample.jointMean (A.frozen d k ω quota).stock
      (fun L=>indicator (test t L))≤((2:Rat)^dyadicOrder v J)⁻¹) :
    let B := A.frozen d k ω quota
    ∃ q,∃ paid : PinSample.Joint B.stock q,
      (∀ t∈T,test t q=false) ∧
      (∀ y,A.incomingIdeal y-3*ε*(v:Rat)≤((B.allocation paid).incomingDegree y:Rat)) ∧
      (∀ h j,∃ u∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName u) := by
  intro B
  obtain ⟨guard,tail,int⟩ := incoming_proof_cutoff_spec C j D J v M ζ ε large
  obtain ⟨d',r',Z',os⟩ := poly
  have geo := X.pin_guard_geometry sz _ rows os
  have num := A.incoming_fee_from_calibration p ζ M δ e ε p0 M0 (Rat.le_of_lt ζ0) ζ1 ds e0 es s up fee
  have debit y := A.incoming_uniform_margin D L C j C0 degree tag X.skeletonEdges X.occupied Z r
    M ζ δ e ε M0 ζ0 δ0 e0 ε0 room low bits guard ⟨d',r',Z',geo.1,geo.2⟩ num int y
  have ideal y := A.incoming_ideal_from_mass M M0 (fun h _ x=>(bounds h.site x).2) room y
  obtain ⟨q,paid,t,c,prov⟩ := A.choose_incoming_from_observed D degree tag d k ω σ quota
    X.skeletonEdges X.occupied Z r mask M M0 bounds
    (fun h hm=>Nat.le_trans (one_hub_load hm) (room h.site))
    p ζ _ _ keep p0 p1 (Rat.le_of_lt ζ0) s obs ideal ceiling ε ε0 (A.incomingTarget ε)
    debit J hosts tail T test size rare
  exact ⟨q,paid,t,fun y=>Rat.le_trans (A.incoming_target_price ε y)
    (Rat.natCast_le_natCast.mpr (c y)),prov⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
