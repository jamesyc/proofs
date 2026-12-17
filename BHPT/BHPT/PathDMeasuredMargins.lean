module
public import BHPT.PathECheckedPrice

@[expose] public section

/-! Nominal D observations perturbed by the actual deliberate
oversampling and the two charged trims, without assuming a new
forecast width. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine DPair DLaw
namespace Nominal
variable (M : Nominal)

def rowTicket (μ ξ eRow : Rat) := eRow+2*ξ+(M.b:Rat)*μ
def colTicket (μ ξ eCol : Rat) := eCol+16*ξ+(M.j:Rat)*(4*μ)
def pinTicket (μ ξ eCol : Rat) := eCol+2*ξ+μ*M.endCenter
def poolTicket (μ ξ eRow : Rat) := 2*eRow+4*ξ+2*μ*(M.b:Rat)
def hitTicket (μ ξ eRow : Rat) := 2*eRow+3*ξ+2*μ*(M.b:Rat)

theorem margins_bumped {μ ξ eRow eCol : Rat}
    (μ0 : 0≤μ) (μlo : μ≤M.vacancy) (μcap : M.terminal+μ≤M.prior^2)
    (F1 : M.prior≤1) (d1 : M.density≤1) (ξ0 : 0≤ξ) (row0 : 0≤eRow) :
    Margins M.b M.j M.q M.before M.prior (M.bumped μ) μ ξ M.endCenter
      M.density M.weight (M.rowTicket μ ξ eRow) (M.colTicket μ ξ eCol)
      (M.poolTicket μ ξ eRow) M.anchor (M.pinTicket μ ξ eCol)
      M.hits (M.hitTicket μ ξ eRow) eRow eCol := by
  have a := M.bumped_unit μ0 μcap
  have qF : M.prior^2≤1 := (CPanel.unit_pow ⟨Rat.le_of_lt M.prior_pos,F1⟩ 2).2
  have agr := M.bumped_agreement μ0 μlo (Rat.le_trans μcap qF) F1
  have d0 := Rat.le_of_lt M.dn
  have j0 := Rat.natCast_nonneg (a:=M.j)
  have b0 := Rat.natCast_nonneg (a:=M.b)
  have g0 := Rat.mul_nonneg M.terminal_nonneg j0
  have t0 := Rat.mul_nonneg b0 μ0
  have p0 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) μ0) b0
  obtain ⟨x,y,z⟩ := M.bumped_rates μ
  refine ⟨a.1,a.2,d0,d1,ξ0,agr,?_,?_,?_,?_,?_,?_⟩
  · unfold rowTicket; grind only
  · unfold rowTicket; grind only
  · unfold colTicket; grind only
  · intro s
    have k : effective M.prior (M.bumped μ) (bank s)*M.endCenter =
        M.anchor-μ*M.endCenter := by
      cases s
      · change effective M.prior (M.bumped μ) .x * _ = _
        rw [x]
        unfold anchor
        grind only
      · change effective M.prior (M.bumped μ) .y * _ = _
        rw [y]
        unfold anchor
        grind only
    rw [k]
    have h : 0≤μ*M.endCenter := Rat.mul_nonneg μ0 g0
    unfold pinTicket
    exact ⟨by grind only,by grind only⟩
  · intro k _
    unfold central baseSize
    rw [x,y]
    have eq :
        (M.vacancy-μ)*(M.density^k*(M.b:Rat)) +
        (M.vacancy-μ)*(M.density^k*(M.b:Rat)) =
          M.weight*M.density^k-(2*μ*(M.b:Rat))*M.density^k := by
      unfold weight
      grind only
    rw [eq]
    have dd := CPanel.unit_pow ⟨d0,d1⟩ k
    have pay := Rat.mul_le_mul_of_nonneg_left dd.2 p0
    rw [Rat.mul_one] at pay
    have loc := Rat.mul_nonneg p0 dd.1
    unfold poolTicket
    exact ⟨by grind only,by grind only⟩
  · unfold adjacency baseSize
    rw [z,Rat.pow_one]
    have e := M.terminals
    have eq :
        2*(M.q:Rat)*M.density +
        ((M.terminal+μ)*(M.density*(M.b:Rat))+(M.terminal+μ)*(M.density*(M.b:Rat))) =
          M.hits+(2*μ*(M.b:Rat))*M.density := by
      unfold hits
      grind only
    rw [eq]
    have pay := Rat.mul_le_mul_of_nonneg_left d1 p0
    rw [Rat.mul_one] at pay
    have loc := Rat.mul_nonneg p0 d0
    unfold hitTicket
    exact ⟨by grind only,by grind only⟩

theorem pool_margin {eps u : Rat} (eps0 : 0≤eps) (d1 : M.density≤1)
    (lower : 5+u≤eps*(M.weight*M.density^2)) :
    Margin M.weight M.density (1-eps) (1+eps) u := by
  have le (i : Nat) (i2 : i≤2) : M.density^2≤M.density^i := by
    have d0 := Rat.le_of_lt M.dn
    have a := Rat.mul_le_mul_of_nonneg_right d1 d0
    have b : i=0∨i=1∨i=2 := by omega
    rcases b with rfl|rfl|rfl
    · simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      exact Rat.le_trans (by simpa only [Rat.one_mul] using a) d1
    · simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      simpa only [Rat.one_mul] using a
    · exact Rat.le_refl
  have w := Rat.le_of_lt M.weight_pos
  constructor <;> intro i i2
  · have h := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (le i i2) w) eps0
    grind only
  · have h := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (le i i2) w) eps0
    grind only
end Nominal
end BHPT.PathCase.StageG.Arm
