module
public import BHPT.TerminalPinScaffoldCharge

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge TerminalMoments
variable {g v K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (X : U.Scaffold v)

/-- The completed skeleton history pays the realized guest roster from
its original schedule. Reverse chronology does not alter the count. -/
theorem nonhub_roster_guest_bound (i : Fin g) :
    (skelSites X.skel i).length≤X.bound.perGuest := by
  rw [skel_guest_size]
  have m := X.bound.guestRoom i
  have eq := congrArg (List.countP (fun j : Fin g => decide (i=j))) X.skel_names
  rw [List.map_reverse,List.countP_reverse] at eq
  exact eq ▸ m

/-- Every original skeleton point uses a distinct represented site in
the combined actual hub and skeleton roster. -/
theorem skeleton_rows_from_schedule (i : Fin g) :
    (U i).skeleton.length≤X.bound.fixedDegree+X.bound.perGuest := by
  have r : (X.occupied i).length≤(rosterIncidence (X.hub++X.skel) (.inr i)).length := by
    have d : ((X.occupied i).map (Sum.inl : Fin v→Name v g)).Nodup :=
      List.Pairwise.map _ (fun _ _ ne e => ne (Sum.inl.inj e)) (X.occupied_nd i)
    rw [←List.length_map (f:=(Sum.inl : Fin v→Name v g))]
    apply d.length_le_of_subset
    intro y m
    obtain ⟨x,z,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,q,rfl⟩ := List.mem_map.mp z
    exact roster_incidence_coverage _ (X.home_all q)
  have h := X.bound.fixedRoom (.inr i)
  have s := X.nonhub_roster_guest_bound i
  rw [guest_sites_card] at s
  simp only [occupied,List.length_map,rosterIncidence,List.filter_append,List.length_append] at r h s
  omega

theorem exceptional_fibre_from_book {n E : Nat} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook X.hub n E a M L) :
    J.pin.exceptional.length*X.bound.fixedDegree≤E*X.bound.fixedDegree :=
  Nat.mul_le_mul_right _ J.pin.exceptional_bound

private theorem squared_add_le (x y b : Nat) (xB : x+1≤b) (yB : y+1≤b) (b2 : 2≤b) :
    x+y≤b^2 := by
  have a : x+y≤2*b := by omega
  have c := Nat.mul_le_mul_right b b2
  rw [Nat.pow_two]
  exact Nat.le_trans a c

private theorem cubic_admission_le (D b : Nat) (db : D+1≤b) (b2 : 2≤b) :
    admissionLimit D*D≤b^6 := by
  have Dle : D≤b := by omega
  unfold admissionLimit
  have u : 2*D*D≤b^3 := by
    rw [show b^3=b*b*b by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul (Nat.mul_le_mul b2 Dle) Dle
  have B : b≤b^4 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤4 by decide)
  have c : D+D*(2*D*D)≤2*b^4 := by
    have d := Nat.mul_le_mul Dle u
    have e : b*b^3=b^4 := (Nat.pow_succ' ..).symm
    rw [e] at d
    omega
  have t := Nat.mul_le_mul (Nat.mul_le_mul_right (b^4) b2) Dle
  have ea : b*b^4*b=b^6 := by rw [←Nat.pow_succ',←Nat.pow_succ]
  rw [ea] at t
  exact Nat.le_trans (Nat.mul_le_mul_right D c) t

/-- Pack the literal exceptional set and skeleton bounds into the
common polylog envelope using only the scaffold's own scalar
parameters. This removes independent row, column and exceptional
count premises from the incoming-pin lane. -/
theorem source_guard_from_book {n E : Nat} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook X.hub n E a M L) (Ebound : E≤admissionLimit X.bound.fixedDegree)
    (z : Nat) (z0 : 0<z)
    (d : X.bound.fixedDegree+1≤2^z) (s : X.bound.perGuest+1≤2^z)
    (c : X.bound.cap+1≤2^z) (r : X.bound.radius≤z) :
    let D := X.bound.fixedDegree
    let sz := D+X.bound.perGuest
    (∀ y,(rosterIncidence X.hub y).length≤D) ∧
    (∀ i,(U i).skeleton.length≤sz) ∧
    D+1≤2^(6*z) ∧ X.bound.radius≤6*z ∧
    J.pin.exceptional.length*D≤2^(6*z) ∧
    X.columnCap*max 1 sz≤2^(6*z) := by
  intro D sz
  let b := (2:Nat)^z
  have b2 : 2≤b := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show 1≤z by omega)
  have tz : z≤6*z := by omega
  have exp : b^6=2^(6*z) := by dsimp [b]; rw [←Nat.pow_mul,Nat.mul_comm]
  have rg := Nat.le_trans (X.exceptional_fibre_from_book J) (Nat.mul_le_mul_right _ Ebound)
  have cc : X.columnCap≤b^2 := squared_add_le D _ b d c b2
  have f : sz≤b^2 := squared_add_le D _ b d s b2
  have one : 1≤b^2 := Nat.one_le_pow 2 b (by omega)
  have mul := Nat.mul_le_mul cc (Nat.max_le.mpr ⟨one,f⟩)
  rw [←Nat.pow_add] at mul
  have power : b^(2+2)≤b^6 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨X.bound.fixedRoom,X.skeleton_rows_from_schedule,Nat.le_trans d
    (Nat.pow_le_pow_right (by decide) tz),Nat.le_trans r tz,
    exp ▸ Nat.le_trans rg (cubic_admission_le D b d b2),
    exp ▸ Nat.le_trans mul power⟩


/-- The source-size premises are now the four scalar plan
bounds. This is the exact geometry bundle consumed by the actual
pre-pin degree allocator. -/
theorem source_calibration_poly {n E : Nat} {a M : Rat} {L : LoadProfile v}
    (J : RosterJointBook X.hub n E a M L) (Ebound : E≤admissionLimit X.bound.fixedDegree)
    (C j : Nat) (C0 : 0<C)
    (poly : let z := C*(v.log2.log2+1)^j
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧ X.bound.cap+1≤2^z ∧ X.bound.radius≤z) :
    let D := X.bound.fixedDegree
    let sz := D+X.bound.perGuest
    let z := (6*C)*(v.log2.log2+1)^j
    (∀ y,(rosterIncidence X.hub y).length≤D) ∧
    (∀ i,(U i).skeleton.length≤sz) ∧
    D+1≤2^z ∧ X.bound.radius≤z ∧ J.pin.exceptional.length*D≤2^z ∧ X.columnCap*max 1 sz≤2^z := by
  let z := C*(v.log2.log2+1)^j
  have z0 : 0<z := Nat.mul_pos C0 (Nat.pow_pos (by omega))
  obtain ⟨d,s,c,r⟩ := poly
  have h := X.source_guard_from_book J Ebound z z0 d s c r
  simpa only [z,Nat.mul_assoc] using h

end BHPT.AtomPrep.AtomDecomposition.Scaffold
