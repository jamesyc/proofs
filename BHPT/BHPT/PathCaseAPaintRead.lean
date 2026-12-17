module
public import BHPT.PathCaseADegreePreDraw
public import BHPT.PathCaseP3Sample

@[expose] public section

/-! Enroll the actual mixed marked/unmarked degree in the original
P3 colour catalogue. Each guest contributes one weighted wire; the
coefficient does not depend on the chosen protection or colour bits. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary PinColor AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} (S : SeatPlan R v)
    (mark : Fin D.jobs.length→Nat→Bool)

theorem path_plain_weight_nonneg (y : Fin v) (i : Fin g) :
    0≤S.pathPlainWeight mark y i := by
  unfold pathPlainWeight
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro x _
  apply Rat.mul_nonneg _ (Rat.le_of_lt ((S.profile a x).first_pos y))
  split
  · exact Rat.le_refl
  · exact Rat.natCast_nonneg

theorem path_mark_weight_nonneg (i : Fin g) :
    0≤S.pathMarkedMass mark i := by
  unfold pathMarkedMass
  refine sum_nonneg _ _ (fun a _ => sum_nonneg _ _ (fun x _ => ?_))
  unfold indicator
  split <;> decide

theorem path_degree_weight_cap (cost : D.Costed w v L) (i : Fin g) (within : (F i).order≤v)
    (y : Fin v) (M : Rat) (M1 : 1≤M) (caps : ∀ a b,((S.law a).orient b).first y≤M) :
    S.pathPlainWeight mark y i+S.pathMarkedMass mark i≤3*(v:Rat)*M := by
  let m := fun a : Fin D.jobs.length => (BulkSeed.emptyRow (R:=R) (S.witness a) a)
  have h := R.total_within (BulkSeed.filler y) (fun _ _=>false) (fun _=>false) cost i within
  have M0 : 0≤M := Rat.le_trans (by decide) M1
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) M0
  rw [Rat.natCast_mul,Rat.natCast_ofNat,PinColor.cast_sum_nat,List.map_map] at u
  apply Rat.le_trans _ u
  unfold pathPlainWeight pathMarkedMass
  rw [←rat_sum_map_add,Rat.mul_comm _ M,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro a _
  unfold AtomTemplate.rowWeight
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  rw [←rat_sum_map_add,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro x _
  change (if mark a x.val then 0 else (localDegree (m a) x:Rat))*(S.profile a x).first y+
    indicator (mark a x.val) ≤ M*((m a).siteWeight x:Rat)
  unfold AtomTemplate.siteWeight
  have e : (S.profile a x).first y≤M := caps a (S.side a x)
  cases mark a x.val
  · simp only [Bool.false_eq_true,ite_false,indicator,Rat.add_zero,Rat.natCast_add,
      Rat.natCast_ofNat]
    have u := Rat.mul_le_mul_of_nonneg_left e (Rat.natCast_nonneg (a:=localDegree (m a) x))
    change _≤M*(1+(localDegree (m a) x:Rat))
    simp only [Rat.mul_add,Rat.mul_one]
    grind
  · simp only [ite_true,indicator,Rat.zero_mul,Rat.zero_add,Rat.natCast_add,Rat.natCast_ofNat]
    change _≤M*(1+(localDegree (m a) x:Rat))
    simp only [Rat.mul_add,Rat.mul_one]
    have e := Rat.mul_nonneg M0 (Rat.natCast_nonneg (a:=localDegree (m a) x))
    grind

theorem path_degree_coefficient_cap (cost : D.Costed w v L) (i : Fin g) (within : (F i).order≤v)
    (P : BulkPaint v g c) (ink : Fin c) (sparse : SparsePalette v g)
    (H : List (HubPlacement v g)) (r : Nat) (y : Fin v)
    (M : Rat) (M1 : 1≤M) (caps : ∀ a b,((S.law a).orient b).first y ≤ M)
    (s : Rat) (s0 : 0<s) (floor : s≤P.density (guestSlotPort i y,ink)) :
    Box (S.pathDegreeCoefficient mark P ink sparse H r y i) (3*M/s/(v:Rat)) := by
  classical
  let ℓ := S.pathPlainWeight mark y i
  let m := S.pathMarkedMass mark i
  let a := if (sparse.ground H r).common i [y] then ℓ else 0
  let d := P.density (guestSlotPort i y,ink)
  let N : Rat := v
  have le := S.path_degree_weight_cap mark cost i within y M M1 caps
  have l0 := S.path_plain_weight_nonneg mark y i
  have m0 := S.path_mark_weight_nonneg mark i
  have a0 : 0≤a ∧ a≤ℓ := by
    unfold a ℓ
    split
    · exact ⟨l0,Rat.le_refl⟩
    · exact ⟨Rat.le_refl,l0⟩
  have pv : 0<N := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have pd : 0<d := by change s≤d at floor; grind
  have p0 := Rat.le_trans (by decide : (0:Rat)≤1) M1
  have dd := Rat.mul_pos (Rat.mul_pos pv pv) pd
  have tp : 0≤3*M/s/N := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) p0) (Rat.le_of_lt (Rat.inv_pos.mpr s0)))
    (Rat.le_of_lt (Rat.inv_pos.mpr pv))
  have an := Rat.mul_nonneg (Rat.add_nonneg a0.1 m0) (Rat.le_of_lt (Rat.inv_pos.mpr dd))
  change Box ((a+m)/(N*N*d)) (3*M/s/N)
  refine ⟨by grind,?_⟩
  apply Rat.le_of_mul_le_mul_right _ dd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt dd)]
  have lower := Rat.mul_le_mul_of_nonneg_left floor
    (Rat.mul_nonneg tp (Rat.mul_nonneg (Rat.le_of_lt pv) (Rat.le_of_lt pv)))
  have vs := Rat.mul_inv_cancel N (Rat.ne_of_gt pv)
  have ss := Rat.mul_inv_cancel s (Rat.ne_of_gt s0)
  have j : 3*M/s/N*(N*N)*s=3*N*M := by
    simp only [Rat.div_def]
    calc
      _ = (3*N*M)*((s*s⁻¹)*(N*N⁻¹)) := by grind
      _ = _ := by rw [ss,vs,Rat.mul_one,Rat.mul_one]
  rw [j] at lower
  change (3*N*M)≤(3*M/s/N*(N*N))*d at lower
  have lower' : 3*N*M≤3*M/s/N*(N*N*d) := by simpa only [Rat.mul_assoc] using lower
  exact Rat.le_trans (show a+m≤3*N*M from by change ℓ+m≤3*N*M at le;grind) lower'

theorem path_degree_menu_calibrated (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat)
    (p : Rat) (p0 : 0≤p)
    (caps : ∀ y i,Box (S.pathDegreeCoefficient mark P ink sparse H r y i) p)
    (M : Nat) (tariff : 2*(v:Rat)*p≤(M:Rat)) (count : g≤2*v) :
    ∀ A∈S.pathDegreeColumns mark P ink sparse H r p p0 caps,
      A.Calibrated M ∧ (∀ q,A.Far (rosterHome H) q) ∧ A.arity=1 ∧ A.cost P≤(M:Rat) := by
  intro A m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  let C := weightedGuestSlot y ink (S.pathDegreeCoefficient mark P ink sparse H r y) p p0 (caps y)
  have sz : (g:Rat)*p≤(M:Rat) := by
    have h := Rat.natCast_le_natCast.mpr count
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h p0) tariff
  refine ⟨⟨by change 0<1; decide,?_,sz⟩,fun q => BulkColumn.weighted_slot_far y ink _ p p0 _ _ q,rfl,
    BulkColumn.weighted_slot_cost y ink _ p p0 _ P M sz⟩
  change (v:Rat)*p≤(M:Rat)
  have h := Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) p0
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan
