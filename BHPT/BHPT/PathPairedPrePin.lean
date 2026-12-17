module
public import BHPT.PhysicalSourceFrame
public import BHPT.PathCaseAPriorCalibration

@[expose] public section

/-! A single measurable height for the P pin clock and both dyadic
rounding bills. The bank denominator need not dominate the host size:
we use the actual sparse host roster, not g v possible pairs. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble PinSample TerminalMoments FamilyAnchorState AtomDecomposition
variable {v g K w c k : Nat} {F : Family g} {U : AtomDecomposition F K}

def pathPinScaleCutoff (w K k : Nat) (G ζ ε π : Rat) : Nat :=
  max (pairedMergeCutoff w K π) (measuredIncomingCutoff (prepCoeff w K) 10 (k+5) G ζ ε)

local notation "D" => (2*hubQuota w K v)

structure PathPinScale (v w K k : Nat) (G ζ ε π : Rat) (Z : PocketMerge) : Prop where
  incoming : IncomingPrices v (prepCoeff w K) 10 (2*hubQuota w K v) (k+5) G ζ ε
  steps : Z.steps≤pairedMultiplier w K*(mergeLogDepth v)^5
  reach : Z.reach+1≤pairedMultiplier w K*(mergeLogDepth v)^5
  degree : 2*hubQuota w K v+1≤2^(pairedMultiplier w K*(mergeLogDepth v)^5)
  loss : Z.loss≤π
  dyad : ((48*(2*hubQuota w K v+1)*(2*hubQuota w K v):Nat):Rat)≤π*((2^Z.steps:Nat):Rat)
  bit : ((2*hubQuota w K v:Nat):Rat)≤π/4*((2^Z.steps:Nat):Rat)
  price : ((2*hubQuota w K v:Nat):Rat)/((2^Z.steps:Nat):Rat)≤π

theorem path_pin_scale {G ζ ε π : Rat}
    (ep : 0<ε) (p : 0<π) (big : pathPinScaleCutoff w K k G ζ ε π≤v) :
    ∃ Z,PathPinScale v w K k G ζ ε π Z := by
  obtain ⟨merge,ret⟩ := Nat.max_le.mp big
  obtain ⟨Z,step,reach,size,loss,dyad,bit,price⟩ := paired_pocket w K v p merge
  have m : 0<mergeLogDepth v := by unfold mergeLogDepth;omega
  have fit := Nat.pow_le_pow_right m (by decide : 1≤10)
  rw [Nat.pow_one] at fit
  have lim : terminalMergeMultiplier w K≤prepCoeff w K := by
    unfold prepCoeff scaffoldMultiplier terminalScaffoldCoefficient pairedMultiplier
    omega
  have h0 : 0<prepCoeff w K := by unfold terminalMergeMultiplier at lim;omega
  have poly := Nat.le_trans (measured_degree w K v)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul lim fit))
  exact ⟨Z,measured_incoming ep poly (Nat.le_trans fit (Nat.le_mul_of_pos_left _ h0)) ret,
    step,reach,size,loss,dyad,bit,price⟩

theorem PathPinScale.prior_rounding {G ζ ε π : Rat} {Z : PocketMerge}
    (R : PathPinScale v w K k G ζ ε π Z)
    (X : U.Scaffold v) (degree : ∀ x,(rosterIncidence X.hub x).length≤D)
    (few : g≤2*v) (v0 : 0<v)
    {a C f : Rat} (f0 : 0<f) (funds : π≤a/2000) (link : π*f⁻¹≤priorLinkRate a C) :
    ((X.hub.length:Rat)/(v:Rat))*(24*((D:Nat):Rat))/((2^Z.steps:Nat):Rat)≤a/2000 ∧
      (((D:Nat):Rat)*f⁻¹)/((2^Z.steps:Nat):Rat)≤priorLinkRate a C/4 := by
  have h : X.hub.length≤2*(D+1)*v := by
    apply Nat.le_trans (bulk_roster_length X.hub X.hub_key_nd D degree)
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ few
  have vp := Rat.natCast_pos.mpr v0
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  rw [Rat.natCast_mul,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt vp),Rat.mul_one] at u
  have q := Rat.mul_le_mul_of_nonneg_right u
    (Rat.mul_nonneg (by decide : (0:Rat)≤24) (Rat.natCast_nonneg (a:=D)))
  have r := R.dyad
  have d := Rat.natCast_pos.mpr (Nat.pow_pos (n:=Z.steps) (by decide : 0<2))
  constructor
  · apply Rat.le_trans _ funds
    apply Rat.le_of_mul_le_mul_right _ d
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d)]
    refine Rat.le_trans q ?_
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at r ⊢
    grind only
  · have z := Rat.mul_le_mul_of_nonneg_right R.bit (Rat.le_of_lt (Rat.inv_pos.mpr f0))
    have x := Rat.mul_le_mul_of_nonneg_right link (Rat.le_of_lt d)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d)]
    simp only [Rat.div_def] at z ⊢
    grind only

theorem PathPinScale.prior_calibration {G ζ ε π : Rat} {Z : PocketMerge}
    (R : PathPinScale v w K k G ζ ε π Z)
    (X : U.Scaffold v) {paint : BulkPaint v g c} (O : BulkHubOffer paint X.hub) (M : BulkSelection O)
    (degree : ∀ x,(rosterIncidence X.hub x).length≤D) (few : g≤2*v)
    (same : paint.rounds=Z.steps)
    (a C f H B δ e τ : Rat)
    (a0 : 0<a) (a1 : a≤1) (C0 : 0≤C) (f0 : 0<f) (H0 : 0≤H) (B0 : 0≤B)
    (b : paint.bank.scale*O.upper≤B)
    (δs : δ≤priorPrecision a C f H B) (e0 : 0≤e) (es : e≤priorPrecision a C f H B)
    (ζs : M.ζ≤priorPrecision a C f H B) (ts : τ≤priorLinkRate a C)
    (funds : π≤a/2000) (link : π*f⁻¹≤priorLinkRate a C)
    (chordCut : priorChordCutoff K a B≤v) :
    X.PathPriorCalibration O M a C f H B δ e τ D := by
  have E0 := (prior_precision_pos a C f H B a0 C0 f0 H0 B0).1
  have bills := R.prior_rounding X degree few O.order f0 funds link
  rw [←same] at bills
  obtain ⟨dr,lr⟩ := bills
  let Q := D
  obtain ⟨s0,s,m0,tilt,mark,logs,room⟩ := prior_chord_choice K v a B a0 B0 chordCut
  obtain ⟨wide,inflate,ζ1,link,old⟩ := prior_precision_spec a C f H B δ e M.ζ τ
    (((Q:Rat)*f⁻¹)/((2^paint.rounds:Nat):Rat)) a0 a1 C0 f0 H0 B0 δs es ζs ts lr
  have t := Rat.mul_le_mul_of_nonneg_left b (by decide : (0:Rat)≤96)
  have aMark := Rat.le_trans (rat_add_le (Rat.le_refl (a:=(3:Rat))) t) mark
  have l := Rat.mul_le_mul_of_nonneg_right b e0
  have wide' := Rat.mul_le_mul_of_nonneg_left l (by decide : (0:Rat)≤48)
  have link' := Rat.mul_le_mul_of_nonneg_left l
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr f0)) (by decide : (0:Rat)≤2))
  exact ⟨E0,s0,s,m0,aMark,tilt,room,logs,inflate,ζ1,by grind only,dr,by grind only,old⟩

end BHPT.AtomPrep.Decomp.Stage
