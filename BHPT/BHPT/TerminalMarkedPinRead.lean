module
public import BHPT.TerminalMarkInstall
public import BHPT.TerminalPinLowerChoice

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)

theorem fixed_credit_binary (w : SourceWeights H) (small : ∀ h j,w h j≤1) (y : Fin v) :
    ∀ f∈B.fixedScores w y,∀ L,f.1.Legal L→f.2 L≤1 := by
  intro f hf L law
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hf
  exact B.fixed_credit_width h (w h) y L law 1 (small h)

noncomputable def weightedLowerSignal (w : SourceWeights H) (y : Fin v) (cap : Nat)
    (L : List (List B.Copy)) : Bool :=
  decide (PinSample.fibreSum ((B.fixedScores w y).map Prod.snd) L<cap)

/-- A fixed source mask can thin the ordered paid pin demand
to binary weights without resampling. The concentration prices
fibre hits, not the number of ordered positions. -/
noncomputable def weightedLowerAlarm (w : SourceWeights H) (unit : ∀ h j,w h j≤1)
    (y : Fin v) (cap D bits : Nat) (ε : Rat) (e0 : 0<ε)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (gap : 0<cap→(cap:Rat)+ε*(v:Rat)≤B.fixedDrift w y)
    (large : ((retentionScale (2*(D+1)) ε*bits:Nat):Rat)≤ε*(v:Rat)/2) :
    Alarm B.stock where
  signal := B.weightedLowerSignal w y cap
  cost := ((2:Rat)^bits)⁻¹
  rare := by
    let Q := B.fixedScores w y
    have one := B.fixed_credit_binary w unit y
    by_cases hp : 0<cap
    · let K := retentionScale (2*(D+1)) ε
      let q := lowerBase K K
      have K0 := retention_scale_pos (2*(D+1)) ε
      have q0 : 0<q := lower_base_pos K K K0 K0
      have q1 : q≤1 := lower_base_le_one K K K0 K0
      have order : H.length≤2*(D+1)*v := by
        apply Nat.le_trans (bulk_roster_length H B.unique D degree)
        rw [Nat.mul_assoc,Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ hosts
      have budget : (Q.map (fun f=>1+(q-1)*f.mean)).prod≤q^cap*((2:Rat)^bits)⁻¹ := by
        apply retention_budget_at_margin Q (2*(D+1)) v cap bits ε e0
        · simpa only [Q,fixedScores,List.length_map,List.length_attach] using order
        · exact one
        · rw [B.fixed_drift]; exact gap hp
        · exact large
      apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos q0 : 0<q^cap)
      have h := binary_fibre_lower Q q0 q1 one cap
      rw [B.fixed_stock] at h
      exact Rat.le_trans h budget
    · have z : cap=0 := by omega
      simp only [weightedLowerSignal,z,Nat.not_lt_zero,decide_false,indicator,Bool.false_eq_true,ite_false,joint_const]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))

end BHPT.AtomPrep.PinMerge.FrozenHubCopies

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)

open scoped Classical in
noncomputable def pinMarkWeight (k : BulkKeep v g) (z : Fin v) :
    FrozenHubCopies.SourceWeights A.hub :=
  fun h j => if (∃ u,J.route.owner u=.inl ⟨h,j⟩) ∧ k (guestSlotPort h.val.guest z)=false then 1 else 0

theorem pin_mark_unit (k : BulkKeep v g) (z : Fin v) : ∀ h j,J.pinMarkWeight k z h j≤1 := by
  intro h j
  unfold pinMarkWeight
  split <;> decide

/-- The row charged by the ordered sampler is the same original
parent row used by Routing.pinned, including unused pin ranks. -/
theorem marked_pin_paid_eq {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r)) (z y : Fin v)
    {L : List (List B.Copy)} (paid : Joint B.stock L) :
    let E := protectedSurvey (D:=D) B.keep y z (fun _ => 1)
      (fun _ => ⟨by decide,Rat.le_refl⟩) 0
    J.route.pinned (B.allocation paid) E.q =
      (PinSample.fibreSum ((B.fixedScores (J.pinMarkWeight B.keep z) y).map Prod.snd) L:Rat) := by
  classical
  intro E
  rw [B.real_fixed_score paid,PinColor.cast_sum_nat]
  unfold Routing.pinned
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_def]
  rw [Orientation.series_map,PinColor.cast_sum_nat,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_def]
  unfold Routing.pinPart Routing.weight Routing.sent
  dsimp only
  split
  next own =>
    let u := Classical.choose own
    have route : J.route.owner u=.inl ⟨h,j⟩ := Classical.choose_spec own
    have guest := J.route.owner_guest u
    rw [route] at guest
    change (A.pinSite h j).1=D.treeOf u at guest
    have guest_eq : h.val.guest=D.treeOf u := (A.hub_guest h).trans guest
    change column (D:=D) y (fun _ => 1) (permitted (fun s => !(B.keep (guestSlotPort s.1 s.2))) z) u
       ((B.allocation paid).assigned h j).tip=_
    unfold column permitted pinMarkWeight
    by_cases hy : ((B.allocation paid).assigned h j).tip=y <;>
      cases hk : B.keep (guestSlotPort h.val.guest z) <;>
      simp [hy,hk,own,←guest_eq,Rat.mul_one]
  next none =>
    have hz : J.pinMarkWeight B.keep z h j=0 := by simp [pinMarkWeight,none]
    rw [hz]
    split <;> rfl

noncomputable def markedPinThreshold {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r)) (y z : Fin v) (ε : Rat) : Nat :=
  (B.fixedDrift (J.pinMarkWeight B.keep z) y-ε*(v:Rat)).floor.toNat

private theorem marked_pin_cap_gap {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r)) (y z : Fin v) (ε : Rat)
    (pos : 0<J.markedPinThreshold B y z ε) :
    (J.markedPinThreshold B y z ε:Rat)+ε*(v:Rat)≤B.fixedDrift (J.pinMarkWeight B.keep z) y := by
  let x := B.fixedDrift (J.pinMarkWeight B.keep z) y-ε*(v:Rat)
  change 0<x.floor.toNat at pos
  have f0 : 0≤x.floor := by omega
  have h := Rat.floor_le x
  change (x.floor.toNat:Rat)+ε*(v:Rat)≤_
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
  unfold x at h
  grind

private theorem marked_pin_cap_round {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r)) (y z : Fin v) (ε : Rat) :
    B.fixedDrift (J.pinMarkWeight B.keep z) y-ε*(v:Rat)-1<(J.markedPinThreshold B y z ε:Rat) := by
  let x := B.fixedDrift (J.pinMarkWeight B.keep z) y-ε*(v:Rat)
  have h := Rat.lt_floor_add_one x
  change x-1<(x.floor.toNat:Rat)
  rw [←Rat.intCast_natCast]
  have q : x.floor≤(x.floor.toNat:Int) := by omega
  have t := Rat.intCast_le_intCast.mpr q
  grind

/-- Insert this card in the existing heterogeneous allocation alarm menu.
Its threshold comes from the actual selected bank; there is no assumed
linear pin demand on guests with no pin parents. -/
noncomputable def markedPinAlarm {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r)) (y z : Fin v)
    (D₀ bits : Nat) (ε : Rat) (e0 : 0<ε)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (large : ((retentionScale (2*(D₀+1)) ε*bits:Nat):Rat)≤ε*(v:Rat)/2) :
    Alarm B.stock :=
  B.weightedLowerAlarm (J.pinMarkWeight B.keep z) (J.pin_mark_unit B.keep z)
    y (J.markedPinThreshold B y z ε) D₀ bits ε e0 hosts degree
    (J.marked_pin_cap_gap B y z ε) large

theorem marked_pin_on_paid_sample {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r)) (y z : Fin v)
    (D₀ bits : Nat) (ε : Rat) (e0 : 0<ε)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (large : ((retentionScale (2*(D₀+1)) ε*bits:Nat):Rat)≤ε*(v:Rat)/2)
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (pass : (J.markedPinAlarm B y z D₀ bits ε e0 hosts degree large).signal L=false) (ρ : Rat) :
    let E := protectedSurvey (D:=D) B.keep y z (fun _ => 1)
      (fun _ => ⟨by decide,Rat.le_refl⟩) ρ
    B.fixedDrift (J.pinMarkWeight B.keep z) y-ε*(v:Rat)-1<
      J.route.pinned (B.allocation paid) E.q := by
  intro E
  have eq := J.marked_pin_paid_eq B z y paid
  change J.route.pinned (B.allocation paid) E.q=_ at eq
  rw [eq]
  have r := J.marked_pin_cap_round B y z ε
  have p : J.markedPinThreshold B y z ε≤PinSample.fibreSum
    ((B.fixedScores (J.pinMarkWeight B.keep z) y).map Prod.snd) L :=
    Nat.le_of_not_gt (of_decide_eq_false pass)
  have q := Rat.natCast_le_natCast.mpr p
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook
