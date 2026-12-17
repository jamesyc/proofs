module
public import BHPT.PathCaseP2P3Readout
public import BHPT.PathCaseP2RowLoss
public import BHPT.PathCaseADegreeBankCost

@[expose] public section
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp PathCase PinColor
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
    {limit : Fin g→Nat} {u t ρ : Rat}
local notation "V" => (v:Rat)
local notation "R₀" => (roleError K B.amp B.floor B.δ B.error B.ε B.μ)

def markError (u t ρ e : Rat) : Rat := 6*u+ρ⁻¹*t+e

private theorem forecast_cost (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (s : 0<ρ) (floor : ∀ i y,ρ≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (u0 : 0≤u) (price : R₀≤u)
    (L : List (Fin g×Fin v)) (small : L.length≤2*v)
    (omitted : (L.map fun z=>B.markedOmitted M z.1 z.2).sum≤V*V*t)
    (bit : Fin g→Fin v→Bool) :
    (L.map fun z=>(indicator (bit z.1 z.2)).abs*(R₀*B.markedNominal M z.1+
      (B.spurSlotPrice z.1 z.2).abs*B.markedOmitted M z.1 z.2)).sum≤V*V*(6*u+ρ⁻¹*t) := by
  have v0 : 0≤V := Rat.natCast_nonneg
  have big := Rat.le_of_lt (Rat.inv_pos.mpr s)
  let charge : Rat := u*(3*V)
  have pos := Rat.mul_nonneg u0 (Rat.mul_nonneg (by decide : (0:Rat)≤3) v0)
  apply Rat.le_trans (b:=(L.map fun z=>charge+ρ⁻¹*B.markedOmitted M z.1 z.2).sum)
  · apply rat_sum_map_le
    intro z _
    have nom := B.paid_marked_total_cap M cost within z.1
    have gone := (B.marked_omitted_le_nominal M z.1 z.2).1
    have col := Rat.mul_le_mul_of_nonneg_right
      (B.spur_slot_abs_cap z.2 z.1 ρ s (floor z.1 z.2)) gone
    have unit := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right price nom.1)
      (Rat.mul_le_mul_of_nonneg_left nom.2 u0)
    have n := Rat.mul_nonneg big gone
    unfold indicator
    split
    · rw [Rat.abs_of_nonneg (by decide : (0:Rat)≤1),Rat.one_mul]
      exact rat_add_le unit col
    rw [Rat.abs_of_nonneg Rat.le_refl,Rat.zero_mul]
    exact Rat.add_nonneg pos n
  rw [rat_sum_map_add,rat_sum_const,rat_sum_map_scale]
  have cv := Rat.natCast_le_natCast.mpr small
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at cv
  apply Rat.le_trans (rat_add_le (Rat.mul_le_mul_of_nonneg_right cv pos)
    (Rat.mul_le_mul_of_nonneg_left omitted big))
  grind only

private theorem unitize {m b r t e : Rat} (vp : 0<V) (x : Box (V*m-V*V*b) (V*V*r))
    (y : Box (b-t) e) : Box (m-V*t) (V*(r+e)) := by
  have k : Box V V := by exact ⟨by grind only,Rat.le_refl⟩
  obtain ⟨lo,hi⟩ := x.add ((k.mul k).mul y)
  constructor
  · apply Rat.le_of_mul_le_mul_left _ vp
    grind only
  · apply Rat.le_of_mul_le_mul_left _ vp
    grind only

theorem marked_meter_quoted (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (vp : 0<v) (s : 0<ρ)
    (floor : ∀ i y,ρ≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (u0 : 0≤u) (price : R₀≤u)
    (L : List (Fin g×Fin v)) (nd : L.Nodup) (small : L.length≤2*v)
    (omitted : (L.map fun z=>B.markedOmitted M z.1 z.2).sum≤V*V*t)
    (bit : Fin g→Fin v→Bool) (target e : Rat)
    (posted : Box ((L.map fun z=>indicator (bit z.1 z.2)*
      B.spurSlotPrice z.1 z.2*(B.markedNominal M z.1/V/V)).sum-target) e) :
    let A := B.policyAt M false
    let w := slotWatch L nd (B.tagged M) (fun i y=>indicator (bit i y))
    Box (w.mean (A.live B.status B.tape) (A.normalized B.status B.tape)-V*target)
        (V*markError u t ρ e) := by
  have h := B.weighted_marked_mean M live loose L nd (fun i y=>indicator (bit i y))
  dsimp only at h
  have q := h.weaken (B.forecast_cost M cost within s floor u0 price L small omitted bit)
  have av := Rat.natCast_pos.mpr vp
  refine unitize av ?_ posted
  rw [←rat_sum_map_scale]
  suffices f : (L.map fun z=>V*V*(indicator (bit z.1 z.2)*B.spurSlotPrice z.1 z.2*(B.markedNominal M z.1/V/V))).sum =
      (L.map fun z=>indicator (bit z.1 z.2)*B.spurSlotPrice z.1 z.2*B.markedNominal M z.1).sum by
    rw [f]; exact q
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  have p : V*(B.markedNominal M z.1/V/V)=B.markedNominal M z.1/V := by
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt av)]
  have r : V*(B.markedNominal M z.1/V)=B.markedNominal M z.1 := by
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt av)]
  rw [show V*V*(indicator (bit z.1 z.2)*B.spurSlotPrice z.1 z.2*(B.markedNominal M z.1/V/V))=
       indicator (bit z.1 z.2)*B.spurSlotPrice z.1 z.2*(V*(V*(B.markedNominal M z.1/V/V))) by grind only,p,r]

theorem row_meter_lost (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (thin : B.Sparse) (short : ∀ a,(B.prior a).length≤2)
    (width : ((3*B.radius:Nat):Rat)≤V*t) (i : Fin g) :
    ((rowSites (v:=v) i).map fun z=>B.markedOmitted M z.1 z.2).sum≤V*V*(9*t) := by
  simp only [rowSites, List.map_map,Function.comp_def]
  apply Rat.le_trans (B.marked_omitted_row M i thin short)
  have r : 3*((B.degree+1)^B.reach+(B.edits+2*(B.degree+1)^B.reach)) ≤ 3*(3*B.radius) := by
    unfold radius;omega
  have u := Rat.natCast_le_natCast.mpr r
  rw [Rat.natCast_mul (a:=3) (b:=3*B.radius),Rat.natCast_ofNat] at u
  obtain ⟨lo,hi⟩ := B.paid_marked_total_cap M cost within i
  have a := Rat.le_trans u (Rat.mul_le_mul_of_nonneg_left width (by decide))
  have b := Rat.mul_le_mul_of_nonneg_right a lo
  have c := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_trans Rat.natCast_nonneg a)
  apply Rat.le_trans (Rat.le_trans b c)
  grind only

theorem col_meter_lost (early : B.Earlier) (cost : D.Costed w v limit)
    (within : ∀ i,(F i).order≤v) (dom : D.Recrop U) (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    {cap : Nat} (capture : U.SmallCapture B.radius cap B.label) (thin : B.Sparse)
    (debt : (cap:Rat)≤V*V*t)
    (geom : (((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat)≤V*t)
    (I : List (Fin g)) (nd : I.Nodup) (y : Fin v) :
    ((colSites I y).map fun z=>B.markedOmitted M z.1 z.2).sum≤V*V*(9*t) := by
  simp only [colSites, List.map_map,Function.comp_def]
  let Z := List.finRange g
  have eq : I.Perm (Z.filter (fun i=>decide (i∈I))) :=
    (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange _).filter _)).mpr
      (fun i=>by simp)
  rw [rat_sum_perm eq, sum_filter_as_ite]
  apply Rat.le_trans (b:=(Z.map fun i=>B.markedOmitted M i y).sum)
  · apply rat_sum_map_le
    intro i _
    split
    · exact Rat.le_refl
    exact (B.marked_omitted_le_nominal M i y).1
  have j := B.marked_all_omission_cost M early cost within dom A palette roster capture thin y
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at j
  have q := rat_add_le (Rat.mul_le_mul_of_nonneg_left debt (by decide : (0:Rat)≤3))
    (Rat.mul_le_mul_of_nonneg_left geom (Rat.mul_nonneg (by decide : (0:Rat)≤3) (Rat.natCast_nonneg (a:=v))))
  apply Rat.le_trans (Rat.le_trans j q)
  have h := Rat.le_trans Rat.natCast_nonneg debt
  grind only

end BHPT.AtomPrep.PinMerge.BulkBoard
