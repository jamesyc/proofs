module
public import BHPT.PathDOrdersScales

@[expose] public section

/-! Choose a Bernoulli rate just above the nominal exact D quota.
The strict overshoot pays both observed stock error and sampling
error; actual rejection is billed by an explicit rounded row and
column budget. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine DPair DLaw TerminalMoments

theorem d_grid_count {b j : Nat} (b16 : 16≤b) (j0 : j≤b) :
    j+(rowsCap j b+colsCap b)≤b^16 := by
  have b0 : 0<b := by omega
  have f : 4*b≤b*b := Nat.mul_le_mul_right _ (by omega)
  have e : hostOrder b+1≤b^2 := by unfold hostOrder; rw [Nat.pow_two]; omega
  have a : b*3+1≤b^2 := by rw [Nat.pow_two]; omega
  have p (k : Nat) : (b*3+1)^k≤b^(2*k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left a _
  have q : (b*3+1)^7≤b^14 := p 7
  have r : (b*3+1)^4≤b^8 := p 4
  have s := Nat.pow_le_pow_left e 2
  rw [←Nat.pow_mul] at s
  change (hostOrder b+1)^2≤b^4 at s
  have t : hostOrder b*2≤b^3 := by
    have n : hostOrder b≤b^2 := by omega
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul n (by omega)
  have v : hostOrder b*(b*2)≤b^4 := by
    have n : hostOrder b≤b^2 := by omega
    have h : b*2≤b^2 := by rw [Nat.pow_two]; omega
    rw [show 4=2+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul n h
  have z : ∀ k,k≤14→b^k≤b^14 := fun k hk=>Nat.pow_le_pow_right b0 hk
  have x : rowsCap j b≤6*b^15 := by
    unfold rowsCap
    have bill : (b*3+1)^7*3+(hostOrder b+1)^2*2+hostOrder b*2≤6*b^14 := by
      have a := Nat.mul_le_mul_right 3 q
      have c := Nat.mul_le_mul_right 2 (Nat.le_trans s (z 4 (by decide)))
      have d := Nat.le_trans t (z 3 (by decide))
      omega
    calc
      _ ≤ b*(6*b^14) := Nat.mul_le_mul j0 bill
      _ = _ := by rw [Nat.pow_succ b 14]; ac_rfl
  have y : colsCap b≤2*b^14 := by
    unfold colsCap
    have a := Nat.le_trans r (z 8 (by decide))
    have c := Nat.le_trans v (z 4 (by decide))
    omega
  have next : b^14≤b^15 := Nat.pow_le_pow_right b0 (by decide)
  have jj : j≤b^15 := Nat.le_trans j0 (by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right b0 (by decide : 1≤15)))
  rw [Nat.pow_succ]
  have cap := Nat.mul_le_mul_left (b^15) b16
  omega

namespace Nominal
variable (M : Nominal)

def bumped (μ : Rat) := (M.terminal+μ)/M.prior^2
def selectNoise (μ : Rat) := μ/8
def rowOvershoot (μ : Rat) := natCeil (2*μ*(M.b:Rat))

theorem bumped_exact (μ : Rat) : M.bumped μ*(M.prior*M.prior)=M.terminal+μ := by
  have e := Rat.div_mul_cancel (a:=M.terminal+μ) (Rat.ne_of_gt (Rat.pow_pos (n:=2) M.prior_pos))
  simpa only [bumped,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using e

theorem bumped_rates (μ : Rat) :
    effective M.prior (M.bumped μ) .x=M.vacancy-μ ∧
    effective M.prior (M.bumped μ) .y=M.vacancy-μ ∧
    effective M.prior (M.bumped μ) .z=M.terminal+μ := by
  have h := M.bumped_exact μ
  constructor
  · simp only [effective,thin,incoming]; rw [h]; unfold prior; grind only
  constructor
  · simp only [effective,thin,incoming]; rw [h]; unfold prior; grind only
  · exact h

theorem bumped_unit {μ : Rat} (μ0 : 0≤μ) (μlim : M.terminal+μ≤M.prior^2) :
    0≤M.bumped μ ∧ M.bumped μ≤1 := by
  have den : 0<M.prior^2 := Rat.pow_pos M.prior_pos
  have x := Rat.div_mul_cancel (a:=M.terminal+μ) (Rat.ne_of_gt den)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ den
  · rw [Rat.zero_mul,bumped,x]
    exact Rat.add_nonneg M.terminal_nonneg μ0
  · rwa [Rat.one_mul,bumped,x]

theorem bumped_agreement {μ : Rat} (μ0 : 0≤μ) (μlim : μ≤M.vacancy)
    (μcap : M.terminal+μ≤1) (F1 : M.prior≤1) :
    Agreement M.prior (M.bumped μ) M.before μ := by
  have w0 := M.vacancy_pos
  have t0 := M.terminal_nonneg
  have F := M.prior_pos
  have defF : M.prior=M.vacancy+M.terminal := rfl
  obtain ⟨x,y,z⟩ := M.bumped_rates μ
  refine ⟨μ0,?_⟩
  intro c
  cases c
  · rw [x]; simp only [before]
    exact ⟨⟨by grind only,by grind only⟩,⟨by grind only,by grind only⟩,⟨by grind only,by grind only⟩⟩
  · rw [y]; simp only [before]
    exact ⟨⟨by grind only,by grind only⟩,⟨by grind only,by grind only⟩,⟨by grind only,by grind only⟩⟩
  · rw [z]; simp only [before]
    exact ⟨⟨by grind only,by grind only⟩,⟨t0,by grind only⟩,⟨by grind only,by grind only⟩⟩

def drawCutoff (μ : Rat) : Nat := max 16 (rawCutoff 16 (selectNoise μ) (1+(4:Rat)*1))

noncomputable def bump_draw {μ ξ : Rat} (μ0 : 0<μ) (ξ0 : 0≤ξ)
    (ξmax : ξ≤selectNoise μ*M.b)
    (μlim : M.terminal+μ≤M.prior^2)
    (j0 : M.j≤M.b) (jq : M.j≤M.q)
    (large : drawCutoff μ≤M.b) :
    Draw M.b M.j M.q M.prior (M.bumped μ) ξ := by
  have e0 : 0<selectNoise μ := Rat.mul_pos μ0 (Rat.inv_pos.mpr (by decide))
  have bound := M.bumped_unit (Rat.le_of_lt μ0) μlim
  have w := M.bumped_exact μ
  have q := M.terminals
  have max' : ξ≤(μ/8)*(M.b:Rat) := ξmax
  have F := M.prior_pos
  have b0 := M.b0
  have lo := Rat.mul_le_mul_of_nonneg_right bound.2 ξ0
  rw [Rat.one_mul] at lo
  have over := natCeil_between (2*μ*(M.b:Rat)) (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt μ0)) Rat.natCast_nonneg)
  refine ⟨M.b,16,selectNoise μ,M.rowOvershoot μ,M.rowOvershoot μ+1,e0,
    Nat.le_trans (Nat.le_max_right ..) large,Nat.le_refl _,j0,
    d_grid_count (Nat.le_trans (Nat.le_max_left ..) large) j0,bound.1,bound.2,?_,?_,?_,?_⟩
  · have pos := Rat.mul_pos (Rat.pow_pos (n:=2) F) b0
    have t := Rat.mul_pos μ0 b0
    have cap := Rat.mul_le_mul_of_nonneg_right μlim (Rat.le_of_lt b0)
    have term := Rat.mul_nonneg M.terminal_nonneg (Rat.le_of_lt b0)
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def] at *
    grind only
  · change (M.q:Rat)+selectNoise μ*(M.b:Rat) ≤ M.bumped μ*(M.prior*M.prior*(M.b:Rat)-ξ)
    rw [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,←Rat.mul_assoc,w,Rat.add_mul,q]
    have X : 2*selectNoise μ≤μ := by
      unfold selectNoise
      rw [Rat.div_def]
      have h : (8:Rat)⁻¹*2≤1 := by decide +kernel
      have hh := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt μ0)
      grind only
    have h := Rat.mul_le_mul_of_nonneg_right X (Rat.le_of_lt b0)
    grind only
  · change M.bumped μ*(M.prior*M.prior*(M.b:Rat)+ξ)+selectNoise μ*(M.b:Rat) ≤
      ((M.q+M.rowOvershoot μ:Nat):Rat)
    rw [Rat.mul_add,←Rat.mul_assoc,w,Rat.add_mul,q,Rat.natCast_add]
    have X : 2*selectNoise μ≤μ := by
      unfold selectNoise
      rw [Rat.div_def]
      have h : (8:Rat)⁻¹*2≤1 := by decide +kernel
      have hh := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt μ0)
      grind only
    have h := Rat.mul_le_mul_of_nonneg_right X (Rat.le_of_lt b0)
    have over' : 2*μ*(M.b:Rat)≤(M.rowOvershoot μ:Rat) := over.1
    grind only
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show M.j≤M.q+1 by omega))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

end Nominal
end BHPT.PathCase.StageG.Arm
