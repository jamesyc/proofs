module
public import BHPT.TerminalOrdinarySlot
public import BHPT.AtomDecompAPgoal

@[expose] public section

/-! The ordinary degree test has a fixed index and coefficient before
the native tapes. A later anchor choice cannot change graph degree,
the rooted bipartition, or the original cut-law book. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary PinMerge AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (S : SeatPlan R v)

noncomputable def degreeWeight (y : Fin v) (i : Fin g) : Rat :=
  ((D.atGuest i).map fun a => ((List.finRange _).map fun x : S.Seat a =>
    (localDegree (BulkSeed.emptyRow (R:=R) (S.witness a) a) x:Rat)*
      (S.profile a x).first y).sum).sum

open scoped Classical in
noncomputable def degreeCoefficient (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat) (y : Fin v) (i : Fin g) :=
  if (sparse.ground H r).common i [y] then
    S.degreeWeight y i/((v:Rat)*(v:Rat)*P.density (guestSlotPort i y,ink))
  else 0

noncomputable def degreeColumn (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat) (y : Fin v)
    (p : Rat) (p0 : 0≤p) (bound : ∀ i,Box (S.degreeCoefficient P ink sparse H r y i) p) :=
  weightedGuestSlot y ink (S.degreeCoefficient P ink sparse H r y) p p0 bound

end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

noncomputable def readSeat : SeatPlan R v where
  p := B.p
  law a := (B.cell a).source
  trials a := (B.cell a).trials

theorem read_seat_eq (S : SeatPlan R v) (rate : B.p=S.p)
    (laws : ∀ a,(B.cell a).source=S.law a) : B.readSeat=S := by
  rcases S with ⟨p,L,t⟩
  change B.p=p at rate
  subst p
  have eq : (fun a => (B.cell a).source)=L := funext laws
  subst L
  unfold readSeat
  congr

theorem degree_from_read_seat (y : Fin v) (i : Fin g) :
    B.ideal i y B.degreeField=B.readSeat.degreeWeight y i := by
  unfold ideal total degreeField SeatPlan.degreeWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold SeatPlan.profile SeatPlan.side
  dsimp only [readSeat]
  rw [B.shape]
  rfl

theorem degree_coeff_fixed (S : SeatPlan R v) (rate : B.p=S.p)
    (laws : ∀ a,(B.cell a).source=S.law a) (y : Fin v) :
    B.degreeSlotCoeff y=S.degreeCoefficient B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach y := by
  funext i
  unfold degreeSlotCoeff SeatPlan.degreeCoefficient
  rw [B.degree_from_read_seat,B.read_seat_eq S rate laws]
  rfl

theorem degree_column_registered (S : SeatPlan R v) (rate : B.p=S.p)
    (laws : ∀ a,(B.cell a).source=S.law a) (y : Fin v) (p : Rat) (p0 : 0≤p)
    (bnd : ∀ i,Box (S.degreeCoefficient B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach y i) p) :
    B.degreeSlotColumn y p p0 (fun i => B.degree_coeff_fixed S rate laws y ▸ bnd i) =
      S.degreeColumn B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach y p p0 bnd := by
  unfold degreeSlotColumn SeatPlan.degreeColumn
  congr 1
  exact B.degree_coeff_fixed S rate laws y

end BHPT.AtomPrep.PinMerge.BulkBoard

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} (S : SeatPlan R v)

theorem degree_weight_cap (cost : D.Costed w v L) (i : Fin g) (within : (F i).order≤v)
    (y : Fin v) (M : Rat) (M0 : 0≤M) (bounds : ∀ a b,((S.law a).orient b).first y ≤ M) :
    0≤S.degreeWeight y i ∧ S.degreeWeight y i≤(3*(v:Rat))*M := by
  constructor
  · apply sum_nonneg
    intro a _
    apply sum_nonneg
    intro x _
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt ((S.profile a x).first_pos y))
  have acts := rat_sum_map_le (D.atGuest i) _ (fun a =>
    ((List.finRange _).map fun x : S.Seat a =>
      ((BulkSeed.emptyRow (R:=R) y a).siteWeight x:Rat)*M).sum) (fun a _ =>
      rat_sum_map_le _ _ _ (fun x _ => by
        have cap : localDegree (BulkSeed.emptyRow (R:=R) (S.witness a) a) x≤
          (BulkSeed.emptyRow (R:=R) y a).siteWeight x := by
          unfold localDegree AtomTemplate.siteWeight
          exact Nat.le_add_left _ _
        apply Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap)
            (Rat.le_of_lt ((S.profile a x).first_pos y)))
        exact Rat.mul_le_mul_of_nonneg_left (bounds a (S.side a x)) Rat.natCast_nonneg))
  change S.degreeWeight y i≤_ at acts
  apply Rat.le_trans acts
  have h := R.total_within (BulkSeed.filler y) (fun _ _ => false) (fun _ => false) cost i within
  have upper := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h) M0
  rw [Rat.natCast_mul,Rat.natCast_ofNat,PinColor.cast_sum_nat,List.map_map,←rat_sum_map_scale,
    Rat.mul_comm M] at upper
  apply Rat.le_trans _ upper
  apply (show ∀ {a b : Rat},a=b→a≤b from by intro a b e;rw [e];exact Rat.le_refl)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change ((List.finRange _).map fun x : Fin (BulkSeed.emptyRow (R:=R) y a).free =>
      ((BulkSeed.emptyRow (R:=R) y a).siteWeight x:Rat)*M).sum =
    M*((BulkSeed.emptyRow (R:=R) y a).rowWeight:Rat)
  unfold AtomTemplate.rowWeight
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,←rat_sum_map_scale]
  exact congrArg List.sum (List.map_congr_left fun x _ => Rat.mul_comm ..)

theorem degree_coefficient_cap (cost : D.Costed w v L) (i : Fin g) (within : (F i).order≤v)
    (P : BulkPaint v g c) (ink : Fin c) (sparse : SparsePalette v g)
    (H : List (HubPlacement v g)) (r : Nat) (y : Fin v)
    (M : Rat) (M0 : 0≤M) (bounds : ∀ a b,((S.law a).orient b).first y ≤ M)
    (s : Rat) (s0 : 0<s) (floor : s≤P.density (guestSlotPort i y,ink)) :
    Box (S.degreeCoefficient P ink sparse H r y i) (3*M/s/(v:Rat)) := by
  classical
  have w := S.degree_weight_cap cost i within y M M0 bounds
  have v0 := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have F0 : 0<P.density (guestSlotPort i y,ink) := by grind
  have ps := Rat.le_of_lt (Rat.inv_pos.mpr s0)
  have pv := Rat.le_of_lt (Rat.inv_pos.mpr v0)
  have p0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤3) M0) ps) pv
  unfold degreeCoefficient
  split
  · have den0 := Rat.mul_pos (Rat.mul_pos v0 v0) F0
    have nonneg := Rat.mul_nonneg w.1 (Rat.le_of_lt (Rat.inv_pos.mpr den0))
    constructor
    · change -(3*M/s/(v:Rat))≤S.degreeWeight y i*((v:Rat)*(v:Rat)*_)⁻¹
      grind
    · apply Rat.le_of_mul_le_mul_right _ den0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt den0)]
      have low := Rat.mul_le_mul_of_nonneg_left floor (Rat.mul_nonneg p0
        (Rat.mul_nonneg (Rat.le_of_lt v0) (Rat.le_of_lt v0)))
      have vs := Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)
      have ss := Rat.mul_inv_cancel _ (Rat.ne_of_gt s0)
      simp only [Rat.div_def] at low ⊢
      have lc (a b c : Rat) : a*(b*c)=b*(a*c) := by rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]
      have eq : 3*M*s⁻¹*(v:Rat)⁻¹*((v:Rat)*(v:Rat))*s=(3*(v:Rat))*M := by
        calc
          _ = (3*(v:Rat)*M)*((s*s⁻¹)*((v:Rat)*(v:Rat)⁻¹)) := by simp only [Rat.mul_comm,Rat.mul_assoc,lc]
          _ = _ := by rw [vs,ss,Rat.mul_one,Rat.mul_one]
      rw [eq] at low
      rw [←Rat.mul_assoc]
      exact Rat.le_trans w.2 low
  exact ⟨by grind,p0⟩
end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary PinColor AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (S : SeatPlan R v)

noncomputable def degreeMenu (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat)
    (p : Rat) (p0 : 0≤p)
    (caps : ∀ y i,Box (S.degreeCoefficient P ink sparse H r y i) p) :=
  (List.finRange v).map fun y => S.degreeColumn P ink sparse H r y p p0 (caps y)

theorem degree_menu_length (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat)
    (p : Rat) (p0 : 0≤p)
    (caps : ∀ y i,Box (S.degreeCoefficient P ink sparse H r y i) p) :
    (S.degreeMenu P ink sparse H r p p0 caps).length=v := by
  simp only [degreeMenu,List.length_map,List.length_finRange]

theorem degree_menu_calibrated (P : BulkPaint v g c) (ink : Fin c)
    (sparse : SparsePalette v g) (H : List (HubPlacement v g)) (r : Nat)
    (p : Rat) (p0 : 0≤p)
    (caps : ∀ y i,Box (S.degreeCoefficient P ink sparse H r y i) p)
    (M : Nat) (tariff : 2*(v:Rat)*p≤(M:Rat)) (count : g≤2*v) :
    ∀ C∈S.degreeMenu P ink sparse H r p p0 caps,C.Calibrated M ∧ ∀ q,C.Far (rosterHome H) q := by
  intro C m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  let W := S.degreeColumn P ink sparse H r y p p0 (caps y)
  refine ⟨⟨by change 0 < 1; exact Nat.zero_lt_succ 0,?_,?_⟩,fun q => BulkColumn.weighted_slot_far y ink _ p p0 (caps y) _ q⟩
  · change (v:Rat)*p≤(M:Rat)
    have lim := Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) p0
    grind
  change (g:Rat)*p≤(M:Rat)
  have h := Rat.natCast_le_natCast.mpr count
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h p0) tariff
end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

theorem degree_registered_readout (S : SeatPlan R v) (rate : B.p=S.p)
    (laws : ∀ a,(B.cell a).source=S.law a)
    (p : Rat) (p0 : 0≤p)
    (caps : ∀ y i,Box (S.degreeCoefficient B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach y i) p)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (status : B.status=(fun a => B.paint.bank.portState B.paint.rounds d k a ω))
    (stock : ∀ i y,0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (δ e : Rat)
    (read : ∀ X∈S.degreeMenu B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach p p0 caps,
      Box (scoreOf (X.late B.paint d k ω) B.tape-X.Estimate B.paint) (3*δ+X.cost B.paint*e))
    (y : Fin v) :
    B.uncoloredDegree y-B.degreeErase y-((v:Rat)*(v:Rat))*
      (3*δ+(S.degreeColumn B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach y p p0 (caps y)).cost B.paint*e)
      ≤ B.incidentPlan y := by
  have m := List.mem_map_of_mem (f:=fun y => S.degreeColumn B.paint B.ink.ordinarySlot
    B.sparse B.bank.roster B.reach y p p0 (caps y)) (List.mem_finRange y)
  have he := B.degree_column_registered S rate laws y p p0 (caps y)
  have q := read _ m
  rw [←he] at q
  rw [←he]
  exact B.degree_slot_comparison y p p0 _ d k ω status (fun i => stock i y) δ e q
end BHPT.AtomPrep.PinMerge.BulkBoard
