module
public import BHPT.TerminalPhysicalPinLoad
public import BHPT.TerminalPhysicalBudgetNative

@[expose] public section

/-! # Native common selector pays the initial degree ledger

Register the nonhub-degree upper tests *together* with the ordered
source, incoming-degree and marked-parent tests. The conclusion is
valid after the atom crop is fixed and for every actual extension
of the chosen old labels. -/

namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge FamilyAnchorState AtomDecomposition PinColor Nibble PinSample
open FamilyAnchorState.NativeAnchorRun (loadBits loadMultiple degree_load_bits)
variable {v g K l w n c : Nat} {F : Family g} (S : Stage F K w l v)
    (X : S.uncut.Scaffold v)

theorem degree_pin_width (big : 16≤v.log2) (sc : AnchorScale w K v) :
    ∀ h j,S.degreePins X h j≤v/loadBits v := by
  obtain ⟨p,_,u⟩ := degree_load_bits big
  have cap : topCut w K v≤v/loadBits v :=
    (Nat.le_div_iff_mul_le p).mpr (Nat.le_trans (Nat.mul_le_mul_left _ u) sc.sparse)
  intro h j
  unfold degreePins Scaffold.pinRow sitePrice nonhubDegrees nonhubWeights
  split
  · exact Nat.le_trans (S.uncut_cap _ _ (by assumption)) cap
  exact Nat.zero_le _

variable {P : BulkPaint v g c} (offer : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    (M : BulkSelection offer)
    {Z : List (Fin v)} {r : Nat} (same : offer.mask=X.actualPinPool Z r)
    {D : AtomDecomposition F K} {R : D.Expansion} (J : TipBook R X n)

theorem take_all_with_degree
    (fit : Fits n F) (w0 : 0<w) (k0 : 0<K)
    (hist : SkeletalHistory v g 1)
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skel : ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (sc : AnchorScale w K v) (big : 16≤v.log2)
    {c₀ : Nat} (c0 : 0<c₀) {e δ : Rat} (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (mark : 3+2*(P.bank.scale*offer.upper)≤(c₀:Rat))
    (read : ∀ u∈S.degreeColumns X fit J.order offer Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e)
    (seed : BulkSeed R v c) (V : BulkSeed.Tests R v)
    {L : Fin g→Nat} {z C ρ : Rat} {d : Nat}
    (ready : S.uncut.Ready L w v (d+5) z C) (v2 : 2≤v)
    (width : ∀ y,(V y).length≤v^d) (z0 : 0<z)
    (cap : Fin v→Nat) (ε : Rat) (ε0 : 0<ε)
    (gap : ∀ y,0<cap y→(cap y:Rat)+ε*(v:Rat)≤(M.namedStock same).fixedDrift (fun _ _=>1) y)
    (large : ((retentionScale (2*(D₀+1)) ε*dyadicOrder v (d+5):Nat):Rat)≤ε*(v:Rat)/2)
    (other : List (Alarm (M.namedStock same).stock)) (room : (other.map Alarm.cost).sum<21/32) :
    let B := M.namedStock same
    ∃ q,∃ paid : Joint B.stock q,
      seed.Passed X B V v z C paid ∧
      (∀ y,cap y≤(B.allocation paid).incomingDegree y) ∧
      (∀ a∈other,a.signal q=false) ∧
      (∀ y x,
        let T := TipBook.protectedSurvey (D:=D) B.keep y x (fun _=>1)
          (fun _=>⟨by decide,Rat.le_refl⟩) ρ
        B.fixedDrift (J.pinMarkWeight B.keep x) y-ε*(v:Rat)-1<
          J.route.pinned (B.allocation paid) T.q) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName k) ∧
      ∀ (crop : S.Crops) {O E} (A : FamilyAnchorState (S.result crop) v O E),
        (∀ i,(A.A i).1=0) → X.extendsOld (B.allocation paid) A.label →
        ∀ y,A.measuredWeight (nonhubDegrees (S.result crop)) [y]≤(8+loadMultiple c₀)*v := by
  intro B
  have forecast := S.degree_drift_from_tape X fit J.order offer Q low D₀ degree tag M same
    e0 e1 d1 mark read
  have narrow := S.degree_pin_width X big sc
  let menu := B.degreePinMenu (S.degreePins X) big c0 narrow forecast
  have fee : ((menu++other).map Alarm.cost).sum<23/32 :=
    B.degree_pin_room _ big c0 narrow forecast other room
  obtain ⟨q,paid,source,incoming,ok,marked,ids⟩ :=
    J.take_all_with_marked (ρ:=ρ) B c w seed V ready v2 width z0 cap D₀ degree ε ε0 gap large _ fee
  refine ⟨q,paid,source,incoming,fun a m=>ok a (List.mem_append_right _ m),marked,ids,?_⟩
  intro crop O E A empty keep y
  have limit := B.degree_pin_pass _ big c0 narrow forecast
    (q:=q) (fun a m=>ok a (List.mem_append_left _ m)) y
  have base := S.skeleton_degree_bound X hist w0 k0 J.v0 bills chron skel y
  rw [S.initial_degree_exact X crop B paid A empty keep y,Nat.add_mul]
  exact Nat.add_le_add base (Nat.le_of_lt limit)

end BHPT.AtomPrep.Decomp.Stage
