module
public import BHPT.TerminalPinSourceBounds
public import BHPT.AtomActualHubSurplus

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (X : U.Scaffold v)

theorem native_hub_guard_cutoff {n E : Nat} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook X.hub n E a M L) (Ebound : E≤admissionLimit X.bound.fixedDegree)
    (C j : Nat) (C0 : 0<C)
    (poly : let z := C*(v.log2.log2+1)^j
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧ X.bound.cap+1≤2^z ∧ X.bound.radius≤z)
    (ζ : Rat) (M0 : 0≤M) (ζ0 : 0<ζ)
    (large : bulkGuardCutoff (5*(6*C)^2) (2*j) M ζ≤v) :
    ∀ h∈X.hub,((guardTargets X.hub X.skeletonEdges X.occupied J.pin.exceptional X.bound.radius h).length:Rat)*
      M*(1+ζ)≤ζ/4*(v:Rat) := by
  let D := X.bound.fixedDegree
  let S := D+X.bound.perGuest
  let z := (6*C)*(v.log2.log2+1)^j
  have z0 : 0<z := Nat.mul_pos (Nat.mul_pos (by decide) C0) (Nat.pow_pos (by omega))
  obtain ⟨deg,rows,d,r,rare,cap⟩ := X.source_calibration_poly J Ebound C j C0 poly
  intro h hm
  have inc : (.inr h.guest : Name v g)∈rosterIncidence X.hub (.inl h.site) :=
    roster_incidence_coverage _ ⟨h,hm,rfl,rfl⟩
  have D1 := Nat.le_trans (List.length_pos_of_mem inc) (deg (.inl h.site))
  have X1 := Nat.le_trans (show 1≤D from D1) (Nat.le_add_right D X.bound.cap)
  have sz : S≤2^z :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right 1 S) (by
      change max 1 S≤(D+X.bound.cap)*max 1 S
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (max 1 S) X1)) cap
  obtain ⟨old,_⟩ := X.pin_guard_geometry S (2^z) rows cap
  have ball : (ballHosts X.hub X.bound.radius h.guest).length≤(D+1)^X.bound.radius :=
    ball_hosts_card X.hub X.bound.radius D h.guest deg
  have b : (guardTargets X.hub X.skeletonEdges X.occupied J.pin.exceptional X.bound.radius h).length≤
      1+(oldNeighbors X.skeletonEdges h.site).length+S+(D+1)^X.bound.radius+J.pin.exceptional.length*D := by
    have q : (U h.guest).skeleton.length≤S := rows h.guest
    have d' : J.pin.exceptional.length≤J.pin.exceptional.length*D := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left J.pin.exceptional.length D1
    unfold guardTargets
    simp only [List.length_cons,List.length_append,occupied,List.length_map]
    split <;> simp_all only [List.length_nil,Nat.add_zero] <;> omega
  have final := guard_column_exponent z D X.bound.radius _ S _ z0 d r (old h.site) sz rare
  have ty : 1+(oldNeighbors X.skeletonEdges h.site).length+S+(D+1)^X.bound.radius+J.pin.exceptional.length*D≤
      D*(1+(oldNeighbors X.skeletonEdges h.site).length+S+(D+1)^X.bound.radius+J.pin.exceptional.length*D) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ D1
  have o := Nat.le_trans b (Nat.le_trans ty final)
  have ex : 5*z^2=(5*(6*C)^2)*(v.log2.log2+1)^(2*j) := by
    unfold z
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 2,Nat.mul_assoc]
  rw [ex] at o
  exact bulk_guard_from_cutoff (5*(6*C)^2) (2*j) M ζ M0 ζ0 v large _ o

end BHPT.AtomPrep.AtomDecomposition.Scaffold
