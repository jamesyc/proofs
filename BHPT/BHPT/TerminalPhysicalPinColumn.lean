module
public import BHPT.TerminalPhysicalInitial
public import BHPT.TerminalNativePinColumns
public import BHPT.AtomPinTapeCredit
public import BHPT.AtomBulkFinishShorePress

@[expose] public section

/-! # Original nonhub-degree pressure on the common pre-injection tape

The least hub quota is used only for the column calibration. It
does not enter the fixed coefficient of the surviving degree bound. -/

namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge FamilyAnchorState AtomDecomposition PinColor Nibble
variable {v g K l w n c : Nat} {F : Family g} (S : Stage F K w l v)
    (X : S.uncut.Scaffold v) (fit : Fits n F) (order : v=hostOrder n)

noncomputable def degreePins : FrozenHubCopies.SourceWeights X.hub :=
  X.pinRow (nonhubDegrees S.uncut)

include fit order in
theorem degreePins_budget :
    (X.hub.map (S.degreePins X).rowMass).sum≤(v:Rat)*(v:Rat) := by
  have inv := nonhub_degree_inventory X.valid fit order
  rw [X.sources_split S.nonhub_degrees_off] at inv
  have p : X.hubSum (nonhubDegrees S.uncut)≤v*v := by omega
  have u := Rat.natCast_le_natCast.mpr p
  rw [Rat.natCast_mul,Scaffold.hubSum,cast_sum_nat,List.map_map] at u
  rw [←List.attach_map_val]
  apply Rat.le_trans _ u
  apply rat_sum_map_le
  intro h _
  rw [(S.degreePins X).row_mass h]
  exact Rat.le_refl

include fit order in
theorem degreePins_box :
    ∀ h∈X.hub,Box ((S.degreePins X).rowMass h) (1*(v:Rat)) := by
  have cap : S.uncut.Modest (nonhubDegrees S.uncut) v := by
    refine ⟨S.nonhub_degrees_off,fun i => ?_⟩
    have h := Tariff.nodup_le (X.valid i).anchorsDistinct
      (J:=List.finRange (F i).order) (fun _ _ => List.mem_finRange _) (F i).graph.degree
    rw [(F i).graph.degree_sum _ (List.nodup_finRange _)
      (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)] at h
    have b : 2*(F i).size≤v := by rw [order,hostOrder];have q := fit.1 i;omega
    apply Nat.le_trans _ (Nat.le_trans h b)
    apply DegreeLedger.sum_map_le
    intro a _
    unfold nonhubDegrees nonhubWeights
    split
    · exact Nat.le_refl _
    exact Nat.zero_le _
  intro h m
  have q := Rat.natCast_le_natCast.mpr (X.pin_width cap ⟨h,m⟩)
  rw [(S.degreePins X).row_mass ⟨h,m⟩,Rat.one_mul]
  exact ⟨Rat.le_trans (by have x : 0≤(v:Rat) := Rat.natCast_nonneg;grind)
    Rat.natCast_nonneg,q⟩

variable {P : BulkPaint v g c} (offer : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)

noncomputable def degreePrice := offer.weightColumn (S.degreePins X) Q low 1 (by decide)
  (S.degreePins_box X fit order)

noncomputable def degreeColumns : List (BulkColumn v g c) :=
  (List.finRange v).map fun y =>
    (S.degreePrice X fit order offer Q low).column offer.order offer.unique D₀ degree tag y

theorem degree_columns_eligible (g₀ h r : Nat) (guests : g≤2*v)
    (size : 2*(D₀+1)*Q≤g₀) (arity : D₀+2≤h) :
    let Y := S.degreeColumns X fit order offer Q low D₀ degree tag
    Y.length=v ∧ (∀ t∈Y,t.Calibrated g₀) ∧
    (∀ t∈Y,t.Far (rosterHome X.hub) r) ∧ (∀ t∈Y,t.arity+1≤h) := by
  intro Y
  have coeff := Rat.natCast_le_natCast.mpr size
  rw [Rat.natCast_mul] at coeff
  refine ⟨by simp [Y,degreeColumns],?_,?_,?_⟩
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    apply BulkHubPrice.calibrated _ _ _ _ _ _ _ _ guests
    change ((2*(D₀+1):Nat):Rat)*(1*(Q:Rat))≤_
    rwa [Rat.one_mul]
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact (S.degreePrice X fit order offer Q low).far offer.order offer.unique D₀ degree tag y r
  · intro t m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact arity

private theorem drift_scalar {v c₀ : Nat} {e δ m t : Rat}
    (v0 : 0<v) (m0 : 0≤m) (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (tm : t≤(v:Rat)*(v:Rat)) (mark : 3+2*m≤(c₀:Rat)) :
    (v:Rat)*(3*δ)+(1+e)*(m/(v:Rat)*t)≤(c₀:Rat)*(v:Rat) := by
  have vp := Rat.natCast_pos.mpr v0
  have vl := Rat.le_of_lt vp
  have price := Rat.mul_nonneg m0 (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  have a := Rat.mul_le_mul_of_nonneg_left tm price
  change m/(v:Rat)*t ≤ m/(v:Rat)*((v:Rat)*(v:Rat)) at a
  rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt vp)] at a
  have f := Rat.mul_le_mul_of_nonneg_left a (by grind : 0≤1+e)
  have b := Rat.mul_le_mul_of_nonneg_right mark vl
  have d := Rat.mul_le_mul_of_nonneg_left d1 vl
  have y := Rat.mul_le_mul_of_nonneg_right e1 (Rat.mul_nonneg m0 vl)
  grind

theorem degree_drift_from_tape (M : BulkSelection offer)
    {mask : HubPlacement v g→Fin v→Bool} (same : offer.mask=mask)
    {c₀ : Nat} {e δ : Rat} (e0 : 0≤e) (e1 : e≤1) (d1 : δ≤1)
    (mark : 3+2*(P.bank.scale*offer.upper)≤(c₀:Rat))
    (read : ∀ u∈S.degreeColumns X fit order offer Q low D₀ degree tag,
      u.Read P M.d M.k M.ω M.σ δ e) (y : Fin v) :
    (M.namedStock same).fixedDrift (S.degreePins X) y≤(c₀:Rat)*(v:Rat) := by
  let V := S.degreePrice X fit order offer Q low
  have col := read _ (List.mem_map_of_mem (a:=y) (List.mem_finRange _))
  have h := V.pressure_shore offer D₀ degree tag y (S.degreePins X).row_mass_nonneg
    M.p M.q M.keep M.p1 (Rat.le_of_lt M.q0) M.q1 δ e e0 M.d M.k M.ω M.σ M.quota col
  change (offer.frozen M.d M.k M.ω M.quota).fixedDrift (S.degreePins X) y≤_
  rw [offer.drift_is_column]
  exact Rat.le_trans h (drift_scalar offer.order
    (Rat.mul_nonneg P.bank.scale_nonneg offer.upper0) e0 e1 d1 (S.degreePins_budget X fit order) mark)

end BHPT.AtomPrep.Decomp.Stage
