module
public import BHPT.PhysicalRails

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot Binary

variable {g K w l v : Nat} {F : Family g} (S : Stage F K w l v)
    (C : S.Crops) (X : S.uncut.Scaffold v)
    {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation X.hub (X.actualPinPool Z r))

noncomputable def scaffoldOn : (S.result C).Scaffold v :=
  ⟨S.sound C, X.hub, X.skel, X.bound, X.hubRun, X.skelRun, X.filler⟩

noncomputable def freshStart (pair cap : Nat) :
    NativeAnchorState (S.result C) v (X.oldSlots O) (X.oldEdges O) :=
  (S.scaffoldOn C X).chargedAnchors O r pair cap

theorem fresh_empty (pair cap : Nat) (i : Fin g) :
    ((S.freshStart C X O pair cap).cur.A i).1=0 := rfl

theorem fresh_preserves (pair cap : Nat) :
    X.extendsOld O (S.freshStart C X O pair cap).cur.label := fun _ _ _ => rfl

theorem fresh_ready (pair cap b : Nat) (radius : X.bound.radius=r)
    (lower : ∀ x,labelMultiplicity (X.initialCharges O) x≤cap+b) :
    (S.freshStart C X O pair cap).ShortReady X.hub r pair cap b :=
  let Y := S.scaffoldOn C X
  ⟨Y.charged_start O r pair cap b lower,Y.initial_guest_far O pair cap radius,
   Y.initial_fixed_far O pair cap radius,rfl,rfl,rfl,rfl⟩

/-- The actual old charge is a linked, not a degree-weighted, pin sum.
The factor w makes the announced host cap genuinely small. -/
noncomputable def linkRates : ChargeRow F := fun i a => w*(S.uncut i).linkDegree a

variable (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)

theorem fresh_credit (y : Fin v) :
    w*labelMultiplicity (X.initialCharges (B.allocation paid)) y =
      X.oldPaid S.linkRates [y]+
      PinSample.fibreSum ((B.fixedScores (X.pinRow S.linkRates) y).map Prod.snd) q := by
  have no : S.uncut.offHubs S.linkRates := by
    intro i a ma
    simp [linkRates,(S.uncut_sound i).link_zero (Or.inr ma)]
  have eq := X.initial_charge_exact (B.allocation paid) 0 0 0 y
  change labelMultiplicity (X.initialCharges (B.allocation paid)) y=
    Series (fun i => (((S.uncut i).placedIDs 0).map (fun a =>
      if y=X.oldLabel (B.allocation paid) i a then anchorCharge S.uncut i a else 0)).sum) at eq
  simp only [AnchorTopology.placedIDs,List.take_zero,List.append_nil] at eq
  rw [eq,←series_mul,B.real_fixed_score paid,Scaffold.oldPaid]
  simp only [List.mem_singleton]
  rw [←X.old_target (B.allocation paid) no y]
  apply congrArg Series
  funext i
  have a := SmallCore.mass_scale (S.uncut i).old w (fun a =>
    if y=X.oldLabel (B.allocation paid) i a then anchorCharge S.uncut i a else 0)
  unfold SmallCore.mass at a
  rw [←a]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have h : u∉(S.uncut i).newOrder := fun m => (S.uncut_sound i).new_not_old m hu
  by_cases yx : y=X.oldLabel (B.allocation paid) i u <;> simp [anchorCharge,h,linkRates,yx]

variable (hist : SkeletalHistory v g 1)
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skel : ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (w0 : 0<w) (K0 : w≤K) (v0 : 0<v)

include bills chron skel w0 K0 v0 in
theorem linked_skeleton (y : Fin v) :
    X.oldPaid S.linkRates [y] ≤ 8*v := by
  have bound : X.oldPaid S.linkRates [y]≤labelMultiplicity (hist.charge 0) y := by
    rw [←S.skeleton_degree_exact X hist bills chron y]
    unfold Scaffold.oldPaid
    have e := SmallCore.mass_scale S.uncut.nonhubSites K (fun s =>
      if X.label s.1 s.2∈[y] then sitePrice (nonhubDegrees S.uncut) s else 0)
    unfold SmallCore.mass at e
    rw [←e]
    apply DegreeLedger.sum_map_le
    intro a m
    have nh : a.2∉(S.uncut a.1).hubs := of_decide_eq_true
      (List.mem_filter.mp (S.uncut.nonhub_sites_mem.mp m)).2
    by_cases t : X.label a.1 a.2∈[y]
    · simp only [ite_eq_left t,sitePrice,linkRates,nonhubDegrees,nonhubWeights,ite_eq_left nh]
      exact Nat.mul_le_mul K0 ((S.uncut_sound a.1).link_degree_le _)
    simp [t]
  apply Nat.le_trans bound
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_ofNat]
  have v1 : 1≤(v:Rat) := Rat.natCast_le_natCast.mpr (show 1≤v from v0)
  have w1 : 1≤(w:Rat) := Rat.natCast_le_natCast.mpr (show 1≤w from w0)
  have s : 7/(w:Rat)≤7 := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr w0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr w0))]
    grind
  have e := Rat.mul_le_mul_of_nonneg_right s (Rat.natCast_nonneg (a:=v))
  have h := skel y
  grind

include bills chron skel w0 K0 v0 in
theorem start_sources (pair cap b : Nat) (radius : X.bound.radius=r) {c₀ : Nat}
    (pin : ∀ y, PinSample.fibreSum ((B.fixedScores (X.pinRow S.linkRates) y).map Prod.snd) q≤
      loadMultiple c₀*v)
    (afford : (8+loadMultiple c₀)*v≤w*(cap+b)) :
    (S.freshStart C X (B.allocation paid) pair cap).ShortReady X.hub r pair cap b := by
  apply S.fresh_ready C X _ pair cap b radius
  intro y
  apply Nat.le_of_mul_le_mul_left _ w0
  rw [S.fresh_credit X B paid]
  apply Nat.le_trans _ afford
  rw [Nat.add_mul]
  exact Nat.add_le_add (S.linked_skeleton X hist bills chron skel w0 K0 v0 y) (pin y)

end BHPT.AtomPrep.Decomp.Stage
