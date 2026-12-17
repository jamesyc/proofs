module
public import BHPT.PathEFReserveFloor

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel
variable {c d k b : Nat} (U : Orders c d k)

def freeFloor : Rat := 1/(2*(U.u:Rat))

theorem freeFloor_normalized : (2*(U.u:Rat))*U.freeFloor=1 := by
  have den : 0<2*(U.u:Rat) := Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1)
  rw [Rat.mul_comm, freeFloor, Rat.div_mul_cancel (Rat.ne_of_gt den)]

theorem physicalDensity_floor (large : U.threshold≤b) :
    1≤4*((U.v:Rat)*(U.v:Rat))*U.physicalDensity b := by
  have hb : 0<b := (U.armNominal large).bn
  have H : 0<hostBudget b := Nat.mul_pos hb (by unfold hostOrder; omega)
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr H)
  rw [Rat.one_mul, Rat.mul_assoc, show U.physicalDensity b*(hostBudget b:Rat)=(U.pathEdges b:Rat)
    from ratio_value H]
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (U.positive_path large).2

theorem sharedEF_one (large : U.threshold≤b) : U.sharedEF b≤1 := by
  let p := U.physicalDensity b
  have pos : 0<(U.v:Rat)*(U.w:Rat)*p := Rat.mul_pos
    (Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.2.1))
    (U.path_density_unit large).1
  apply Rat.le_of_mul_le_mul_right _ pos
  change U.sharedEF b*((U.v:Rat)*(U.w:Rat)*p)≤1*((U.v:Rat)*(U.w:Rat)*p)
  rw [U.sharedEF_normalized large,Rat.one_mul]
  have vw : 10*(U.v:Rat)≤(U.w:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (show 10*U.v≤U.w from by have := U.sparse; omega)
  have vp : 0≤(U.v:Rat)*p := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (U.path_density_unit large).1)
  have cond := Rat.mul_le_mul_of_nonneg_right vw vp
  have h := U.physicalDensity_floor large
  change 1≤4*((U.v:Rat)*(U.v:Rat))*p at h
  have h' := Rat.mul_le_mul_of_nonneg_left h (by decide +kernel : (0:Rat)≤5/2)
  have e : (5/2:Rat)*(4*((U.v:Rat)*(U.v:Rat))*p)=10*(U.v:Rat)*((U.v:Rat)*p) := by
    simp only [Rat.div_def]; grind only
  rw [Rat.mul_one,e] at h'
  have q := Rat.le_trans h' cond
  exact (show (U.w:Rat)*((U.v:Rat)*p)=(U.v:Rat)*(U.w:Rat)*p by grind only) ▸ q

theorem e_reserve_margin (large : U.threshold≤b) (wide : 16*U.w≤hostOrder b)
    {mass n loss : Rat} (massle : mass≤U.physicalDensity b) (n0 : 0≤n)
    (vote : loss≤(b:Rat)^2/(4*((U.v:Rat)*(U.w:Rat)))) :
    loss+(11/10*U.sharedEF b)*((b:Rat)*(b:Rat)*mass) ≤
      (U.pending b:Rat)*(U.middle b:Rat)+11*n/2 := by
  let p := U.physicalDensity b
  let V := (U.v:Rat)*(U.w:Rat)
  let B := (b:Rat)*(b:Rat)
  have V0 : 0<V := Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1)
    (Rat.natCast_pos.mpr U.positive.2.2.1)
  have B0 : 0≤B := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have sw : 0≤(11/10)*U.sharedEF b := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (U.sharedEF_positive large))
  have mw := Rat.mul_le_mul_of_nonneg_left massle B0
  have e0 := Rat.mul_le_mul_of_nonneg_left mw sw
  change (11/10)*U.sharedEF b*(B*mass)≤(11/10)*U.sharedEF b*(B*p) at e0
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at vote
  change loss≤B/( 4*V) at vote
  have nV : 0<4*V := Rat.mul_pos (by decide +kernel) V0
  have loss' := Rat.mul_le_mul_of_nonneg_right vote (Rat.le_of_lt nV)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt nV)] at loss'
  have exactShare : (11/10)*U.sharedEF b*(B*p)*(4*V)=11*B := by
    calc
      _ = ((11/10)*4)*B*(U.sharedEF b*(V*p)) := by grind only
      _ = ((11/10)*4)*B*(5/2) := by rw [U.sharedEF_normalized large]
      _ = _ := by simp only [Rat.div_def]; grind only
  have paid : (11/10)*U.sharedEF b*(B*mass)*(4*V)≤11*B := by
    simpa only [exactShare] using Rat.mul_le_mul_of_nonneg_right e0 (Rat.le_of_lt nV)
  have qj := U.pending_middle_floor wide
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at qj
  change 3*B≤(U.pending b:Rat)*(U.middle b:Rat)*(U.v:Rat)*(U.w:Rat) at qj
  have qj' := Rat.mul_le_mul_of_nonneg_left qj (by decide +kernel : (0:Rat)≤4)
  have sum : (loss+(11/10)*U.sharedEF b*(B*mass))*(4*V)≤
      ((U.pending b:Rat)*(U.middle b:Rat))*(4*V) := by
    rw [Rat.add_mul]
    have l : 4*(3*B)=12*B := by grind only
    have r : 4*((U.pending b:Rat)*(U.middle b:Rat)*(U.v:Rat)*(U.w:Rat)) =
        ((U.pending b:Rat)*(U.middle b:Rat))*(4*V) := by unfold V; grind only
    rw [l,r] at qj'
    grind only
  have out := Rat.le_of_mul_le_mul_right sum nV
  have plus : 0≤11*n/2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) n0)
    (by decide +kernel : (0:Rat)≤(2:Rat)⁻¹)
  grind only

theorem longSlack_shared (large : U.threshold≤b) {α Δ ΔD e : Rat}
    (a : 4/5≤α) (a1 : α≤1)
    (w : e≤U.freeFloor*(U.physicalDensity b)^2*(hostOrder b:Rat)/8)
    (ed : ΔD≤U.freeFloor*(U.physicalDensity b)^2*α^2/16)
    (ee : Δ≤reserveRate U.freeFloor (U.physicalDensity b) α (U.sharedEF b)/2)
    (eg : e≤U.freeFloor*U.freeFloor*(U.long b:Rat)/2) :
    LongSlack b (U.long b) U.h U.l U.freeFloor (U.physicalDensity b) α (U.sharedEF b) Δ ΔD e := by
  have unit := U.path_density_unit large
  have lu : 0≤U.freeFloor := Rat.le_of_lt
    (Rat.mul_pos (by decide +kernel) (Rat.inv_pos.mpr
      (Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1))))
  have floors := orders_rate_fit U (by rw [U.freeFloor_normalized]; exact Rat.le_refl) (U.sharedEF_long large a)
  exact LongSlack.from_rates (U.armNominal large).bn lu ⟨Rat.le_of_lt unit.1,unit.2⟩
    ⟨Rat.le_trans (by decide +kernel) a,a1⟩
    ⟨Rat.le_of_lt (U.sharedEF_positive large),U.sharedEF_one large⟩ w ed ee floors.1 eg floors.2

end BHPT.PathCase.StageG.Orders
