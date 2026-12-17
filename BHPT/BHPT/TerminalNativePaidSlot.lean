module
public import BHPT.TerminalNativePressureTransfer
public import BHPT.TerminalMergeCalibration

@[expose] public section

/-! # Close the entire measured slot invoice with actual source counts.

The structural tariff is chosen before the atom size: the surcharge only uses
a unit bound for the posting error. The smaller stochastic tolerance can
depend on the eventual atom size. No extra exception-count assumption is used.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp

def slotRows (K : Nat) (α ρ : Rat) : Rat :=
  3+(bulkCatalogueBound K α ρ:Rat)*((2*K+1:Nat):Rat)

def slotAmplification (α ρ : Rat) : Rat := α^3/(ρ^36)

def slotRoleSlope (K : Nat) (α ρ μ : Rat) : Rat :=
  (slotRows K α ρ+(ρ^36)⁻¹+slotAmplification α ρ*(slotRows K α ρ+1))/μ

def slotStructuralSurcharge (α ρ μ : Rat) : Rat :=
  (slotAmplification α ρ+1)/μ+ρ⁻¹*(ρ⁻¹*α)

def slotStructuralTariff (α ρ μ κ : Rat) : Nat :=
  ((slotStructuralSurcharge α ρ μ)/(κ/40)).ceil.toNat+1

def slotTolerance (K : Nat) (α ρ μ κ : Rat) : Rat :=
  min (1/slotRows K α ρ) ((κ/40)/(3*slotRoleSlope K α ρ μ+ρ⁻¹))

private theorem rows_pos (K : Nat) (α ρ : Rat) : 0<slotRows K α ρ := by
  unfold slotRows
  have m := Rat.mul_nonneg (Rat.natCast_nonneg (a:=bulkCatalogueBound K α ρ))
    (Rat.natCast_nonneg (a:=2*K+1))
  grind

private theorem amp0 {α ρ : Rat} (a0 : 0≤α) (p0 : 0<ρ) :
    0≤slotAmplification α ρ :=
  Rat.mul_nonneg (Rat.pow_nonneg a0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos p0)))

private theorem slope_pos {K : Nat} {α ρ μ : Rat} (a0 : 0≤α) (p0 : 0<ρ) (m0 : 0<μ) :
    0<slotRoleSlope K α ρ μ := by
  have t := rows_pos K α ρ
  have ai := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) p0))
  have ax := Rat.mul_nonneg (amp0 a0 p0) (show 0≤slotRows K α ρ+1 by grind)
  exact Rat.mul_pos (show 0<slotRows K α ρ+(ρ^36)⁻¹+
    slotAmplification α ρ*(slotRows K α ρ+1) by grind) (Rat.inv_pos.mpr m0)

theorem slotTolerance_pos (K : Nat) {α ρ μ κ : Rat}
    (a0 : 0≤α) (p0 : 0<ρ) (m0 : 0<μ) (k0 : 0<κ) :
    0<slotTolerance K α ρ μ κ := by
  have j := Rat.mul_pos (by decide : (0:Rat)<3) (slope_pos (K:=K) a0 p0 m0)
  have k := Rat.inv_pos.mpr p0
  have u : 0<κ/40 := Rat.mul_pos k0 (Rat.inv_pos.mpr (by decide : (0:Rat)<40))
  have l : 0<1/slotRows K α ρ := Rat.mul_pos (by decide) (Rat.inv_pos.mpr (rows_pos K α ρ))
  have r : 0<(κ/40)/(3*slotRoleSlope K α ρ μ+ρ⁻¹) :=
    Rat.mul_pos u (Rat.inv_pos.mpr (show 0<3*slotRoleSlope K α ρ μ+ρ⁻¹ by grind))
  rw [slotTolerance,Rat.min_def]
  split <;> assumption

private theorem norm_rows {K : Nat} {α ρ δ e τ : Rat} (δs : δ≤τ) (es : e≤τ) :
    rowError K α ρ δ e≤slotRows K α ρ*τ := by
  unfold rowError slotRows
  rw [Rat.add_mul]
  have a : 3*δ≤3*τ := Rat.mul_le_mul_of_nonneg_left δs (by decide)
  have b := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left es (Rat.natCast_nonneg (a:=2*K+1)))
    (Rat.natCast_nonneg (a:=bulkCatalogueBound K α ρ))
  have c : (bulkCatalogueBound K α ρ:Rat)*(((2*K+1:Nat):Rat)*e)≤
      (bulkCatalogueBound K α ρ:Rat)*((2*K+1:Nat):Rat)*τ := by
    simpa only [Rat.mul_assoc] using b
  exact rat_add_le a c

private theorem norm_slope {K : Nat} {α ρ μ δ e ε τ : Rat}
    (a0 : 0≤α) (p0 : 0<ρ) (m0 : 0<μ)
    (δs : δ≤τ) (es : e≤τ) (εs : ε≤τ) :
    roleError K α ρ δ e ε μ≤slotRoleSlope K α ρ μ*τ := by
  have a := norm_rows (K:=K) (α:=α) (ρ:=ρ) δs es
  have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) p0))
  have b := Rat.mul_le_mul_of_nonneg_left εs p
  have c := Rat.mul_le_mul_of_nonneg_left (rat_add_le a εs) (amp0 a0 p0)
  have d := Rat.mul_le_mul_of_nonneg_right (rat_add_le (rat_add_le a b) c)
    (Rat.le_of_lt (Rat.inv_pos.mpr m0))
  have aux (R P A M t : Rat) :
      (R+P+A*(R+1))*M*t = (R*t+P*t+A*(R*t+t))*M := by
    calc
      _ = (R+P+A*(R+1))*(M*t) := Rat.mul_assoc ..
      _ = (R+P+A*(R+1))*(t*M) := by rw [Rat.mul_comm M t]
      _ = (R+P+A*(R+1))*t*M := (Rat.mul_assoc ..).symm
      _ = _ := by
        congr 1
        rw [Rat.add_mul,Rat.add_mul,Rat.mul_assoc A, Rat.add_mul (a:=R) (b:=1), Rat.one_mul]
  show _*μ⁻¹≤_
  rw [show slotRoleSlope K α ρ μ*τ=_ from aux _ _ _ _ _]
  exact d

/-- Choose *rounding/measurement* precision after K, without changing the
fixed inflation of the native bank. One merge still handles all the piles. -/
def slotMergePrecision (K : Nat) (α ρ μ κ ζ : Rat) : Rat :=
  min ζ (slotTolerance K α ρ μ κ)

theorem calibrated_slot_merge (w K : Nat) {α ρ μ κ ζ : Rat}
    (a0 : 0≤α) (p0 : 0<ρ) (m0 : 0<μ) (k0 : 0<κ) (z0 : 0<ζ)
    (v : Nat) (large : terminalMergeCutoff w K (slotMergePrecision K α ρ μ κ ζ)≤v) :
    ∃ Z : PocketMerge,
      let b := mergeLogDepth v
      let a := terminalMergeMultiplier w K
      let P := 2*Decomp.hubQuota w K v
      let q := slotMergePrecision K α ρ μ κ ζ
      0 < q/8 ∧ Z.loss ≤ q/8 ∧ q≤ζ ∧
      Z.steps ≤ a*b^5 ∧ Z.reach+1 ≤ a*b^5 ∧ P+1 ≤ 2^(a*b^5) ∧
      (P:Rat) ≤ q/4*((2^Z.steps:Nat):Rat) ∧
      q/8≤slotTolerance K α ρ μ κ ∧ Z.loss≤slotTolerance K α ρ μ κ ∧
      ∀ s t u : Rat,
        s≤slotTolerance K α ρ μ κ/12 →
        t≤slotTolerance K α ρ μ κ/12 →
        u≤slotTolerance K α ρ μ κ/12 →
        s+t+(u+6*Z.loss)≤slotTolerance K α ρ μ κ := by
  let q := slotMergePrecision K α ρ μ κ ζ
  let τ := slotTolerance K α ρ μ κ
  have τ0 := slotTolerance_pos K a0 p0 m0 k0
  have bounds : 0<q ∧ q≤ζ ∧ q≤τ := by
    dsimp only [q,slotMergePrecision,τ]
    rw [Rat.min_def]
    split <;> grind
  obtain ⟨Z,δp,loss,steps,reach,piles,quota⟩ :=
    terminal_merge_schedule w K q bounds.1 v large
  have qt : q/8≤τ/8 :=
    Rat.mul_le_mul_of_nonneg_right bounds.2.2 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<8)))
  have qτ : q/8≤τ := by dsimp only [Rat.div_def] at *; grind
  refine ⟨Z,δp,loss,bounds.2.1,steps,reach,piles,quota,qτ,Rat.le_trans loss qτ,?_⟩
  intro s t u hs ht hu
  have z := Rat.le_trans loss qt
  dsimp only [Rat.div_def] at *
  grind

variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

namespace BulkBoard

/-- On the actual census, all three debit components are paid at once:
point-law error, literal exceptional-role incidence, and the signed bank fee.
The source uses the existing structural tariff of the original decomposition. -/
theorem census_debit_paid (B : BulkBoard R v c) {L : Fin g→Nat} (cost : D.Costed w v L)
    {κ err : Rat} (κ0 : 0<κ)
    (tariff : slotStructuralTariff B.amp B.floor B.μ κ≤w)
    (δsmall : B.δ≤slotTolerance K B.amp B.floor B.μ κ)
    (esmall : B.error≤slotTolerance K B.amp B.floor B.μ κ)
    (fenceSmall : B.ε≤slotTolerance K B.amp B.floor B.μ κ)
    (bankSmall : err≤slotTolerance K B.amp B.floor B.μ κ)
    (i : Fin g) (y : Fin v) :
    B.debit (B.census i y _ B.plain_coeffs) err≤κ/20*(v:Rat) := by
  let T := B.census i y _ B.plain_coeffs
  let τ := slotTolerance K B.amp B.floor B.μ κ
  let W := slotStructuralSurcharge B.amp B.floor B.μ
  let ℓ := slotRoleSlope K B.amp B.floor B.μ
  have a0 : 0≤B.amp := Rat.le_trans (by decide) B.window.constant
  have p0 := B.bank.positive
  have m0 := B.window.min
  have τ1 : τ≤1/slotRows K B.amp B.floor := by
    dsimp [τ,slotTolerance]
    rw [Rat.min_def]
    split <;> grind
  have τ2 : τ≤(κ/40)/(3*ℓ+B.floor⁻¹) := by
    dsimp [τ,slotTolerance,ℓ]
    rw [Rat.min_def]
    split <;> grind
  have rr := norm_rows (K:=K) (α:=B.amp) (ρ:=B.floor) δsmall esmall
  have rpos := rows_pos K B.amp B.floor
  have row1 : rowError K B.amp B.floor B.δ B.error≤1 := by
    apply Rat.le_trans rr
    have h := Rat.mul_le_mul_of_nonneg_left τ1 (Rat.le_of_lt rpos)
    rw [Rat.div_def,Rat.one_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt rpos)] at h
    exact h
  have fee : T.fee err≤B.floor⁻¹*((v:Rat)*τ) :=
    Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left bankSmall Rat.natCast_nonneg) T.pos
  have lr := norm_slope (K:=K) a0 p0 m0 δsmall esmall fenceSmall
  have role : BulkReport.error B*((3*v:Nat):Rat)≤ℓ*τ*(3*(v:Rat)) := by
    rw [Rat.natCast_mul]
    exact Rat.mul_le_mul_of_nonneg_right lr (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have renorm (L τ S v : Rat) :
      L*τ*(3*v)+S*(v*τ) = (3*L+S)*τ*v := by
    rw [Rat.add_mul,Rat.add_mul]
    congr 1 <;> grind
  have s : 0<3*ℓ+B.floor⁻¹ := by
    have h := Rat.mul_pos (by decide : (0:Rat)<3) (slope_pos (K:=K) a0 p0 m0)
    have t := Rat.inv_pos.mpr p0
    dsimp [ℓ] at *
    grind
  have both : BulkReport.error B*((3*v:Nat):Rat)+T.fee err≤κ/40*(v:Rat) := by
    have u := rat_add_le role fee
    rw [renorm] at u
    have t := Rat.mul_le_mul_of_nonneg_right τ2 (Rat.le_of_lt s)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt s),Rat.mul_comm τ] at t
    exact Rat.le_trans u (Rat.mul_le_mul_of_nonneg_right t Rat.natCast_nonneg)
  have sc : T.surcharge≤W := by
    have t := Rat.mul_le_mul_of_nonneg_right
      (rat_add_le (Rat.le_refl (a:=slotAmplification B.amp B.floor)) row1)
      (Rat.le_of_lt (Rat.inv_pos.mpr m0))
    have u : T.ticket≤B.floor⁻¹*(B.floor⁻¹*B.amp) := by
      change B.floor⁻¹*(B.floor⁻¹*B.amp^1)≤_
      rw [Rat.pow_one]
      exact Rat.le_refl
    exact rat_add_le t u
  have htar : W/(κ/40)≤(w:Rat) := by
    refine Rat.le_trans Rat.le_ceil ?_
    rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]
    change (W/(κ/40)).ceil.toNat+1≤w at tariff
    omega
  have k : 0<κ/40 := Rat.mul_pos κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<40))
  have ht := Rat.mul_le_mul_of_nonneg_right htar (Rat.le_of_lt k)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt k)] at ht
  have count := Rat.natCast_le_natCast.mpr (R.budget B.label B.slots B.edges cost i)
  rw [Rat.natCast_mul] at count
  let E := R.exceptionCost B.label B.slots B.edges i
  have exc : T.surcharge*(E:Rat)≤κ/40*(v:Rat) := calc
    _ ≤ W*(E:Rat) := Rat.mul_le_mul_of_nonneg_right sc Rat.natCast_nonneg
    _ ≤ ((w:Rat)*(κ/40))*(E:Rat) := Rat.mul_le_mul_of_nonneg_right ht Rat.natCast_nonneg
    _ = (κ/40)*((w:Rat)*(E:Rat)) := by rw [Rat.mul_comm (w:Rat), Rat.mul_assoc]
    _ ≤ _ := Rat.mul_le_mul_of_nonneg_left count (Rat.le_of_lt k)
  change (BulkReport.error B*((3*v:Nat):Rat)+T.surcharge*(E:Rat))+T.fee err≤_
  have sum := rat_add_le both exc
  rw [←Rat.add_mul,show κ/40+κ/40=κ/20 by grind] at sum
  rw [show ∀ a b c : Rat,(a+b)+c=(a+c)+b by intros;ac_rfl]
  exact sum

/-- Feed the full paid invoice into the existing matching room consumer. -/
theorem census_room_paid (B : BulkBoard R v c) {L : Fin g→Nat} (cost : D.Costed w v L)
    {κ err : Rat} (κ0 : 0<κ)
    (tariff : slotStructuralTariff B.amp B.floor B.μ κ≤w)
    (δsmall : B.δ≤slotTolerance K B.amp B.floor B.μ κ)
    (esmall : B.error≤slotTolerance K B.amp B.floor B.μ κ)
    (fenceSmall : B.ε≤slotTolerance K B.amp B.floor B.μ κ)
    (bankSmall : err≤slotTolerance K B.amp B.floor B.μ κ)
    (i : Fin g) (y : Fin v)
    (lead : B.slotPrice i y*B.ideal i y (fun _ _ => 1)≤(1-κ/20)*(v:Rat)) :
    B.room err i y≤(v:Rat) := by
  unfold room
  have h := rat_add_le lead (B.census_debit_paid cost κ0 tariff δsmall esmall fenceSmall bankSmall i y)
  rwa [←Rat.add_mul,show 1-κ/20+κ/20=1 by grind,Rat.one_mul] at h

end BulkBoard
end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

/-- Exact room for the original native sampler and provisional program.
This feeds the slot consumer of `settled_pressure_from_banked`. -/
theorem settled_slot_paid {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ err : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)
    (tariff : slotStructuralTariff α C.jointFloor μ C.κ≤w)
    (δsmall : δ≤slotTolerance K α C.jointFloor μ C.κ)
    (esmall : e≤slotTolerance K α C.jointFloor μ C.κ)
    (fenceSmall : ε≤slotTolerance K α C.jointFloor μ C.κ)
    (bankSmall : err≤slotTolerance K α C.jointFloor μ C.κ)
    (i : Fin g) (y : Fin v) :
    let H := provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win
    H.room err i y≤(v:Rat) :=
  (provisionalPressureBoard T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win).census_room_paid cost C.κ0 tariff
    δsmall esmall fenceSmall bankSmall i y
    (settled_slot_headroom T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win i y)

end BHPT.AtomPrep.AtomDecomposition.Expansion
