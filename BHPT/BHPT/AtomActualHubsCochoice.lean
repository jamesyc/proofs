module
public import BHPT.AtomActualHubScale

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor

def installedRosterOffers {v g : Nat} (H : List (HubPlacement v g))
    (pos : ∀ h∈H,0<h.pins) : List (NativeHubOffer v g) :=
  H.attach.map (fun h => rosterHubOffer h.val (pos h.val h.property))

theorem roster_offer_mem {v g : Nat} (H : List (HubPlacement v g))
    (pos : ∀ h∈H,0<h.pins) (h : HubPlacement v g) (m : h∈H) :
    rosterHubOffer h (pos h m)∈installedRosterOffers H pos :=
  List.mem_map.mpr ⟨⟨h,m⟩,List.mem_attach _ _,rfl⟩

private theorem band_lower (z μ : Rat) (b : Box (μ-(1+z)) (z/2)) : 1+z/2≤μ := by
  have h := b.1
  grind

private theorem band_count_upper (z δ μ F W : Rat) (z0 : 0<z) (δS : δ≤z/8)
    (h : μ-(1+z)≤z/2) (f : F-μ≤δ) (w : W≤F+δ) : W≤1+2*z := by
  grind

private theorem gain_compare {a b : Rat} (h : a≤b) : 1-b≤1-a := by grind

/-- Actual hub quota and atom tags, simultaneously, with the read
budgets derived from the roster and the same eventual host scale.
The remaining surplus input is simply a lower target for the
already computed protected-forecast means. -/
theorem realize_actual_hub_quota_and_tags (K C j : Nat) (C2 : 2≤C) (δ ζ : Rat)
    (δ0 : 0<δ) (ζ0 : 0<ζ) (ζ1 : ζ≤1) (δsmall : δ≤ζ/8) :
    ∃ v₀ : Nat,∀ {v g c : Nat},v≥v₀→
      ∀ (H : List (HubPlacement v g)) (_pos : ∀ h∈H,0<h.pins) (_nd : (H.map hubKey).Nodup)
      (B : NativeBank v g) (_named : B.named (rosterHome H)) (M : HubPlacement v g→Fin v→Bool)
      (O : Fin v→Fin v→Rat) (_lines : B.lines=(rosterPins H M).map RosterPin.line)
      (_mass : ∀ a∈rosterPins H M,B.mass a.line=rosterBase O a.hub a.tip)
      (K₀ : Rat) (_K0 : 0≤K₀) (_cap : ∀ h∈H,∀ y,M h y=true→O h.site y≤K₀)
      (D P : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D) (_low : ∀ h∈H,v≤P*h.pins)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat) (_s0 : 0≤s) (_s1 : s≤1)
      (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (_e0 : 0≤e) (_ε : e≤ζ/8)
      (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (p : NativePort v g→Rat) (_pB : ∀ a,0≤p a∧p a≤1)
      (J : List (AtomTupleForecast v g c)) (_count : J.length+H.length≤v^K) (S : Nat) (_S0 : 0<S)
      (_norm : B.scale*K₀≤(S:Rat)) (_cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤(S:Rat))
      (_poly : let z := C*(v.log2.log2+1)^j
        c+1≤2^z ∧ D+1≤2^z ∧ P+1≤2^z ∧ n≤z ∧ d+1≤z ∧ S≤2^z ∧ (∀ t∈J,t.tags.length+1≤2^z))
      (_bands : ∀ h∈H,Box
        ((h.pins:Rat)⁻¹*expectation p (allNativePorts v g) (B.forecast n (rosterHubTest h))-(1+ζ)) (ζ/2))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses stock (allNativePorts v g)),
          (∀ h∈H,h.pins≤B.selectedHubCount n d keep (rosterHubTest h) ω ∧
            (h.pins:Rat)⁻¹*(B.selectedHubCount n d keep (rosterHubTest h) ω:Rat)≤1+2*ζ) ∧
          (∀ t∈J,Box
            (scoreOf (t.colorRows stock (fun u => B.portState n d keep u ω)) σ-
              t.predictedTaggedMass B n stock (allNativePorts v g) p)
            (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) := by
  have C0 : 0<C := by omega
  obtain ⟨Q₀,choose⟩ := choose_joint_hub_and_atom_rows (8*K) δ δ0
  obtain ⟨q₀,qs⟩ := eventual_sample_scale Q₀
  obtain ⟨a₀,asym⟩ := eventual_actual_bulk_read_amplifier C j C0
  refine ⟨max 16 (max q₀ a₀),?_⟩
  intro v g c large H pos nd B names M O lines mass K₀ K0 cap D P degree low n d n0 s lo e s0 s1 l0 l1 e0 ε gain
    stock p pB J count S S0 norm cal poly bands far
  have v16 : 16≤v := Nat.le_trans (Nat.le_max_left ..) large
  have v0 : 0<v := by omega
  have vq : q₀≤v := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) large
  have va : a₀≤v := Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) large
  let Q := sampleScale v
  let X := installedRosterOffers H pos
  obtain ⟨cb,Db,Pb,nb,db,Sb,tb⟩ := poly
  have count' : J.length+X.length≤Q^(8*K) := by
    apply sample_scale_test_count v _ K v16
    simpa only [X,installedRosterOffers,List.length_map,List.length_attach] using count
  have jt (t : AtomTupleForecast v g c) (m : t∈J) :=
    actual_tuple_read_credits_fit t v0 D n d S S0 (cal t m)
      (asym v va t.tags.length c D n d S (tb t m) cb Db nb db Sb)
  have hz : 2≤C*(v.log2.log2+1)^j :=
    Nat.le_trans C2 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have three : 3≤2^(C*(v.log2.log2+1)^j) :=
    Nat.le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) hz)
  have small := asym v va 2 0 P n d S three (Nat.le_trans (by decide) three) Pb nb db Sb
  have ht (x : NativeHubOffer v g) (m : x∈X) :
      VerifiedReadBudget (allNativePorts v g) (x.outerRows B n) Q ∧
      ∀ keep,let T := B.hubOfferTest n keep x
        TupleCreditFits Q (T.rowCredit (2^n) n d,T.totalCredit (2^n) n d) := by
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
    exact installed_hub_sample_fit B H M O h.val (pos h.val h.property) v0 nd h.property K₀ K0
      lines mass (cap h.val h.property) n d P S S0 norm (low h.val h.property) small
  obtain ⟨keep,hk,ω,hw,σ,hs,hub,tags⟩ := choose Q (qs v vq) H B names D degree n d n0 s lo e
    s0 s1 l0 l1 e0 gain stock p pB J X count' (S:Rat) Rat.natCast_nonneg v0 cal
    (fun t m => (jt t m).1) (fun t m => (jt t m).2.2) (fun t m => (jt t m).2.1)
    (fun x m => (ht x m).1) (fun keep x m => (ht x m).2 keep) far
  refine ⟨keep,hk,ω,hw,σ,hs,?_,tags⟩
  intro h m
  let x := rosterHubOffer h (pos h m)
  have q := hub x (roster_offer_mem H pos h m)
  let mean := expectation p (allNativePorts v g) (B.forecast n (rosterHubTest h))
  have b : Box (x.unit*mean-(1+ζ)) (ζ/2) := bands h m
  have low := band_lower ζ (x.unit*mean) b
  have w := shared_hub_surplus_pays x ζ δ _ _ (((2^n:Nat):Rat)*lo^n) _
    ζ0 ζ1 δsmall low q.1 (Rat.le_trans (gain_compare ε) gain) q.2.1
  change x.demand≤B.selectedHubCount n d keep x.line ω ∧
    x.unit*(B.selectedHubCount n d keep x.line ω:Rat)≤1+2*ζ
  exact ⟨w,band_count_upper ζ δ _ _ _ ζ0 δsmall b.2 q.1.2 q.2.2⟩

end BHPT.AtomPrep.PinMerge
