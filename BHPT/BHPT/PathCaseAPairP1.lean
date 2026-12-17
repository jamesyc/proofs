module
public import BHPT.PathCaseAPairMarkRoster
public import BHPT.PathCaseAPairClip
public import BHPT.PathCaseAPairUnnormalize
public import BHPT.PathCaseAWorkingMarginals

@[expose] public section

/-! The P1 coefficient pays the exact corrected two-shore ideal on the
genuine cropped jobs. The only extra charge is the explicitly counted
clipped guest stock. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge AtomDecomposition PathCase.PTilt
variable {g K w l c n A D₀ : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder n)) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K (hostOrder n)) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion}
    (B : BulkBoard R (hostOrder n) c) (clean : R.clean (S.flagged C high ok))
local notation "D" => AtomDecomposition.Trim.body (S.trim C high ok)
local notation "v" => hostOrder n
local notation "v0" => Nat.succ_pos (2*n)
local notation "mark" => (fun a x=>SpurChain.marked (S.pathChanges C high ok clean B a) x)
variable {H : List (HubPlacement (hostOrder n) g)} {b M : Rat}

theorem path_p1_contact_upper (L : RosterJointBook H n A b M (rosterLoadProfile H n v0))
    (U : Volume C n) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (t0 : 0<b/2) (t1 : b/2≤1) (u1 : 1≤M+b/2)
    (src : Fin (D).jobs.length→Option (Fin v))
    (owned : ∀ j,src j=none ∨ ∃ h∈H,src j=some h.site ∧ h.guest=(B.job j).guest)
    (regular : L.RegularSources) (stock : 0<(rosterLoadProfile H n v0).stock)
    (unexceptional : ∀ i,0<(C i).count→i∉L.badGuests)
    (degree : ∀ x,(rosterIncidence H (.inl x)).length≤D₀)
    {limit : Fin g→Nat} (cost : (D).Costed w v limit) (within : ∀ i,(W.family i).order≤v)
    (count : B.ordinaryEdges≤(U.ordinary:Rat)+(tipsDue C:Rat))
    (Q : PathJointBook L (U.input (L.cutLaw v0 b0 b1 m1 none)
      (S.preTiltParents C high ok B L v0 b0 b1 m1 src)))
    (laws : ∀ j,(B.cell j).source=Q.cutLaw v0 t0 t1 u1 (src j))
    (f : Edge (hostOrder n)) (d : Rat) (d0 : 0≤d)
    (reference : p1Joint (L.law none) (U.input (L.cutLaw v0 b0 b1 m1 none)
      (S.preTiltParents C high ok B L v0 b0 b1 m1 src)) f.low f.high≤d) :
    ((List.finRange g).map fun i=>B.readSeat.pathPairInterior mark i f.low f.high).sum+
      B.readSeat.pairTarget f ≤ ((v:Nat):Rat)^2*d+
        6*((M+b/2)/(b/2))*((A*D₀:Nat):Rat)*(v:Rat) := by
  let J := L.cutLaw v0 b0 b1 m1 none
  let A₀ := S.preTiltParents C high ok B L v0 b0 b1 m1 src
  let I := U.input J A₀
  let q := 2*BulkBoard.pathFlux (L.law none) I f.low f.high
  let h := (M+b/2)/(b/2)
  have q0 : 0≤q := Rat.mul_nonneg (by decide)
    (BulkBoard.path_flux_nonneg L I Q f.low f.high (Rat.le_of_lt t0))
  have h0 : 0≤h := Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr t0))
  have joint (j : Fin (D).jobs.length) (good : ∀ x,L.allowed (src j) x=true) :
      BulkBoard.joint (B.cell j).source f.low f.high=q := by
    unfold BulkBoard.joint
    rw [laws]
    exact BulkBoard.path_flux_source L I stock Q (src j) f.low f.high t0 t1 u1 good
  have sep (j : Fin (D).jobs.length) :
      BulkBoard.joint (B.readSeat.law j) f.low f.high≤q+
        (if (B.job j).guest∈L.badGuests then 2*h else 0) := by
    change BulkBoard.joint (B.cell j).source f.low f.high≤_
    by_cases m : (B.job j).guest∈L.badGuests
    · rw [ite_eq_left m]
      have x := Q.path_cutlaw_joint_cap t0 t1 u1 (src j) f.low f.high
      have z := Q.path_cutlaw_joint_cap t0 t1 u1 (src j) f.high f.low
      change _≤h at x z
      unfold BulkBoard.joint
      rw [laws]
      grind
    · rw [ite_eq_right m,Rat.add_zero]
      have good : ∀ x,L.allowed (src j) x=true := by
        rcases owned j with e|⟨a,ha,e,eq⟩
        · rw [e]; exact L.normal_all
        rw [e]
        exact L.healthy regular ha _ eq m
      rw [joint j good]
      exact Rat.le_refl
  have raw := B.readSeat.path_clipped_ideal_upper mark B rfl cost within v0 L.badGuests f q0
    (Rat.mul_nonneg (by decide) h0) sep
  have good := S.marked_sources_open C high ok B L regular src owned unexceptional
  have exact_marks := S.path_mark_patch_roster C high ok B clean f.low f.high
  have replace : ((tipList C).map fun t=>
        let a := (S.locator C high ok t).1
        let p := (R.origin a).up (S.tip_parent C high ok t)
        (B.cell a).root.firstMass (B.cell a).trials f.low p+
          (B.cell a).root.firstMass (B.cell a).trials f.high p-
          BulkBoard.joint (B.cell a).source f.low f.high).sum =
      ((tipList C).map fun t=>A₀.shifted I.shift t f.low+A₀.shifted I.shift t f.high).sum-
        (tipsDue C:Rat)*q := by
    rw [←tip_count,←rat_sum_const,←rat_sum_map_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    have y := S.pretilt_parent_shifted C high ok B L I Q b0 b1 m1 t0 t1 u1 src laws t (good t) f.low
    have z := S.pretilt_parent_shifted C high ok B L I Q b0 b1 m1 t0 t1 u1 src laws t (good t) f.high
    dsimp only at y z ⊢
    change A₀.shifted I.shift t f.low=_ at y
    change A₀.shifted I.shift t f.high=_ at z
    rw [←y,←z,joint _ (good t)]
  rw [exact_marks,replace] at raw
  have bound := Rat.mul_le_mul_of_nonneg_right count q0
  have cl := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (L.few_bad degree))
      (Rat.mul_nonneg (by decide : (0:Rat)≤3) (Rat.mul_nonneg (by decide : (0:Rat)≤2) h0)))
    (Rat.natCast_nonneg (a:=v))
  have m := U.path_paid_pair_room J A₀ (L.law none) f.low f.high reference d0
  change 2*(U.ordinary:Rat)*BulkBoard.pathFlux (L.law none) I f.low f.high+
      ((tipList C).map fun t=>A₀.shifted I.shift t f.low+A₀.shifted I.shift t f.high).sum≤(v:Rat)^2*d at m
  rw [show 2*(U.ordinary:Rat)*BulkBoard.pathFlux (L.law none) I f.low f.high=(U.ordinary:Rat)*q from by unfold q; grind] at m
  change (U.ordinary:Rat)*q+
      ((tipList C).map fun t=>A₀.shifted I.shift t f.low+A₀.shifted I.shift t f.high).sum≤_ at m
  grind

end BHPT.AtomPrep.Parity.Program
