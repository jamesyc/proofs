module
public import BHPT.SmallCoreMaskRectangle

@[expose] public section

/-! Derive the bulk masked reach test from every rectangle, using
actual guest and host lists and no quantification over abstract mass. -/
namespace BHPT.SmallCore.MaskGram
open SafePairs
variable {b q : Nat}

def hitCount (mask : Fin b→Fin q→Bool) (Y : List (Fin q)) (i : Fin b) : Rat :=
  rowMass Y (bit mask i)

theorem discrepancy_hits (σ : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b)) (Y : List (Fin q)) :
    discrepancy σ mask I Y =
      rowMass I (hitCount mask Y)-σ*(I.length:Rat)*(Y.length:Rat) := by
  unfold discrepancy column
  rw [←rowMass_swap]
  have point (i : Fin b) :
      rowMass Y (fun x => centered σ mask i x) =
        hitCount mask Y i+(-(σ*(Y.length:Rat))) := by
    have eq (x : Fin q) : centered σ mask i x=bit mask i x+(-σ) := by unfold centered; grind
    rw [rowMass_congr Y _ _ (fun x _ => eq x),rowMass_add,rowMass_const]
    unfold hitCount
    grind
  rw [rowMass_congr I _ _ (fun i _ => point i),rowMass_add,rowMass_const]
  grind

def poorGuests (σ ρ : Rat) (mask : Fin b→Fin q→Bool) (Y : List (Fin q)) : List (Fin b) :=
  (List.finRange b).filter fun i => decide (hitCount mask Y i<(1:Rat)/2*σ*ρ*(q:Rat))

theorem few_poor_guests (σ ρ ζ s : Rat) (mask : Fin b→Fin q→Bool) (Y : List (Fin q))
    (unit : 0<σ) (ρ0 : 0<ρ) (q0 : 0<q)
    (large : ρ*(q:Rat)≤(Y.length:Rat)) (calibrate : ζ≤(1:Rat)/2*σ*ρ*s)
    (rectangle : ∀ I : List (Fin b),I.Nodup→
      -(ζ*(q:Rat)*(q:Rat))≤discrepancy σ mask I Y) :
    ((poorGuests σ ρ mask Y).length:Rat)≤s*(q:Rat) := by
  let I := poorGuests σ ρ mask Y
  have g := rectangle I ((List.nodup_finRange _).filter _)
  rw [discrepancy_hits] at g
  have each (i : Fin b) (im : i∈I) : hitCount mask Y i≤(1:Rat)/2*σ*ρ*(q:Rat) := by
    exact Rat.le_of_lt (of_decide_eq_true (List.mem_filter.mp im).2)
  have hires := rowMass_le I _ _ each
  rw [rowMass_const] at hires
  have allNonneg : 0≤(I.length:Rat) := Rat.natCast_nonneg
  have low := Rat.mul_le_mul_of_nonneg_left large (Rat.mul_nonneg (Rat.le_of_lt unit) allNonneg)
  have eps := Rat.mul_le_mul_of_nonneg_right calibrate (Rat.mul_nonneg (Rat.natCast_nonneg (a:=q)) (Rat.natCast_nonneg (a:=q)))
  have factor : 0<(1:Rat)/2*σ*ρ*(q:Rat) :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide +kernel) unit) ρ0) (Rat.natCast_pos.mpr q0)
  change (I.length:Rat)≤s*(q:Rat)
  apply Rat.le_of_mul_le_mul_right _ factor
  grind

/-- If the actual mask meets the witness set in more labels than were
excluded, some actual witness remains eligible. No guessed reach test
on the greedy process is necessary. -/
theorem witness_survives {X banned : List (Fin q)} (distinct : X.Nodup)
    (mask : Fin q→Bool) (count : banned.length<(X.filter mask).length) :
    ∃ x∈X,mask x=true ∧ x∉banned := by
  obtain ⟨x,xm,fresh⟩ := fresh_of_length_lt (distinct.filter _) count
  exact ⟨x,(List.mem_filter.mp xm).1,(List.mem_filter.mp xm).2,fresh⟩

end BHPT.SmallCore.MaskGram
