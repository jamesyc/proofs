module
public import BHPT.PathCaseADegreeLocalFloor
public import BHPT.PathCaseAPinStock
public import BHPT.PathCaseATrimLinks

@[expose] public section

/-! The P1 signed perturbation does not change the exceptional-source
list. At a bad guest, charge the original job size, not a separate
factor for each marked vertex or for each quantifier in the profile. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
open PathCase.PTilt
variable {v g c K w n A D₀ : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)
    {H : List (HubPlacement v g)} {b M : Rat} {P : LoadProfile v}

def pathFlux (J : SignedJointLaw v) (I : Input v) (y z : Fin v) :=
  ((J.pathAlter I).joint (y,z)+(J.pathAlter I).joint (z,y))/2

theorem path_flux_nonneg (L : RosterJointBook H n A b M P) (I : Input v)
    (Q : PathJointBook L I) (y z : Fin v) (b0 : 0≤b/2) :
    0≤pathFlux (L.law none) I y z := by
  have h := Q.entries none y z (L.normal_all y) (L.normal_all z)
  have k := Q.entries none z y (L.normal_all z) (L.normal_all y)
  rw [Q.exactLaw] at h k
  unfold pathFlux
  simp only [Rat.div_def]
  have f : 0≤((L.law none).pathAlter I).joint (y,z) := Rat.le_trans b0 h
  have j : 0≤((L.law none).pathAlter I).joint (z,y) := Rat.le_trans b0 k
  exact Rat.mul_nonneg (Rat.add_nonneg f j) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))

theorem path_flux_source (L : RosterJointBook H n A b M P) (I : Input v)
    (stock : 0<P.stock) (Q : PathJointBook L I) (s : Option (Fin v)) (y z : Fin v)
    (b0 : 0<b/2) (b1 : b/2≤1) (m1 : 1≤M+b/2)
    (good : ∀ x,L.allowed s x=true) :
    (Q.cutLaw I.positive b0 b1 m1 s).joint (y,z)+
      (Q.cutLaw I.positive b0 b1 m1 s).joint (z,y)=2*pathFlux (L.law none) I y z := by
  rw [PathJointBook.cutLaw,dite_eq_left good]
  change (Q.law s).joint (y,z)+(Q.law s).joint (z,y)=_
  rw [Q.exactLaw]
  have e : pathFlux (L.law s) I y z=pathFlux (L.law none) I y z := by
    unfold pathFlux
    rw [(L.law s).path_alter_symmetric,(L.law none).path_alter_symmetric,
      L.path_spine_common stock s,L.path_spine_common stock none]
  rw [←e,pathFlux,Rat.mul_comm (2:Rat),Rat.div_mul_cancel (by decide : (2:Rat)≠0)]

theorem uncolored_path_roster_loss (cost : D.Costed w v limit)
    (links : ∀ i,((D i).anchors.map (D i).linkDegree).sum=2*(D i).linkCount)
    (within : ∀ i,(F i).order≤v) (y : Fin v)
    (L : RosterJointBook H n A b M P) (I : Input v) (Q : PathJointBook L I)
    (degree : ∀ x,(rosterIncidence H (.inl x)).length≤D₀)
    (regular : L.RegularSources) (stock : 0<P.stock)
    (b0 : 0<b/2) (b1 : b/2≤1) (m1 : 1≤M+b/2)
    (src : Fin D.jobs.length→Option (Fin v))
    (owned : ∀ j,src j=none ∨ ∃ h∈H,src j=some h.site ∧ h.guest=(B.job j).guest)
    (laws : ∀ j,(B.cell j).source=Q.cutLaw I.positive b0 b1 m1 (src j)) :
    (B.ordinaryEdges-linkCharge D)*(2*anchorSum (pathFlux (L.law none) I y)) -
      (6*(M+b/2))*(v:Rat)*(v:Rat)*((A*D₀:Nat):Rat) ≤
      (v:Rat)*(B.uncoloredDegree y+B.sourcePlan (fun _=>1) y) := by
  classical
  let q := pathFlux (L.law none) I y
  let bad := fun j (_ : Fin v) => decide ((B.job j).guest∈L.badGuests)
  have q0 : 0≤anchorSum q := by
    apply sum_nonneg
    intro z _
    exact path_flux_nonneg L I Q y z (Rat.le_of_lt b0)
  have qcap (z) : q z≤M+b/2 := by
    have e := (Q.bounds none y z).2
    have f := (Q.bounds none z y).2
    rw [Q.exactLaw] at e f
    change pathFlux (L.law none) I y z≤_
    unfold pathFlux
    have c := Rat.mul_inv_cancel (2:Rat) (by decide)
    simp only [Rat.div_def]
    grind
  have s (j z) (no : bad j z=false) :
      (B.cell j).source.joint (y,z)+(B.cell j).source.joint (z,y)=2*q z := by
    have good : ∀ x,L.allowed (src j) x=true := by
      rcases owned j with h|⟨u,mu,h,eq⟩
      · rw [h]; exact L.normal_all
      rw [h]
      exact L.healthy regular mu _ eq (of_decide_eq_false no)
    rw [laws]
    exact path_flux_source L I stock Q (src j) y z b0 b1 m1 good
  have e := B.uncolored_defect_of_link_sum cost links y q _ q0 qcap bad s
  have amount := B.damaged_guests_cap cost within L.badGuests bad
    (fun j z e => show _ from of_decide_eq_true e)
  have d : ((L.badGuests.length:Nat):Rat)≤((A*D₀:Nat):Rat) :=
    Rat.natCast_le_natCast.mpr (L.few_bad degree)
  have h := Rat.le_trans amount (Rat.mul_le_mul_of_nonneg_right d
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤3) Rat.natCast_nonneg) Rat.natCast_nonneg))
  have fee := Rat.mul_le_mul_of_nonneg_left h
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_trans (by decide : (0:Rat)≤1) m1))
  change (B.ordinaryEdges-linkCharge D)*(2*anchorSum q) - _ ≤ _
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard
