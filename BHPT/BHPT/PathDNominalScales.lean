module
public import BHPT.PathCFromRealB

@[expose] public section

/-! Nominal, exact Stage D market centers. The ordinary pool is on
both shores; the terminal rate is on the paired indices. These
identities are proved before introducing the scalar error windows. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine DPair DLaw

structure Nominal where
  b : Nat
  j : Nat
  q : Nat
  openFinal : Rat
  density : Rat
  bn : 0<b
  fn : 0<openFinal
  dn : 0<density

namespace Nominal
variable (M : Nominal)
def terminal : Rat := (M.q:Rat)/(M.b:Rat)
def vacancy : Rat := M.openFinal+3*M.terminal
def prior : Rat := M.vacancy+M.terminal
def chooseRate : Rat := M.terminal/M.prior^2
def weight : Rat := 2*(M.b:Rat)*M.vacancy
def endCenter : Rat := M.terminal*(M.j:Rat)
def anchor : Rat := M.vacancy*M.endCenter
def hits : Rat := 4*(M.q:Rat)*M.density
def edgeCharge : Rat := 4*(M.q:Rat)*(M.j:Rat)/((M.b:Rat)^2*M.density)
def slotCharge : Rat := 6*(M.q:Rat)/M.weight
def before : Role→Rat
  | .x | .y => M.vacancy
  | .z => M.terminal

theorem b0 : 0<(M.b:Rat) := Rat.natCast_pos.mpr M.bn
theorem terminal_nonneg : 0≤M.terminal := by
  unfold terminal
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr M.b0))
theorem vacancy_pos : 0<M.vacancy := by
  have h := M.fn
  have k := M.terminal_nonneg
  unfold vacancy
  grind only
theorem prior_pos : 0<M.prior := by
  have h := M.vacancy_pos
  have k := M.terminal_nonneg
  unfold prior
  grind only
theorem weight_pos : 0<M.weight :=
  Rat.mul_pos (Rat.mul_pos (by decide) M.b0) M.vacancy_pos

theorem choose_exact : M.chooseRate*(M.prior*M.prior)=M.terminal := by
  have e := Rat.div_mul_cancel (a:=M.terminal) (Rat.ne_of_gt (Rat.pow_pos (n:=2) M.prior_pos))
  simpa only [chooseRate,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using e

theorem rates : ∀ r,effective M.prior M.chooseRate r=M.before r := by
  intro r
  have h := M.choose_exact
  cases r <;> simp only [effective,thin,incoming,before] <;> rw [h] <;> unfold prior <;> grind only

theorem pools (k : Nat) :
    central M.prior M.chooseRate M.density M.b k = M.weight*M.density^k := by
  unfold central baseSize weight
  rw [M.rates,M.rates]
  simp only [before]
  grind only

theorem terminals : M.terminal*(M.b:Rat) = (M.q:Rat) :=
  Rat.div_mul_cancel (Rat.ne_of_gt M.b0)

theorem observations :
    (∀ s,effective M.prior M.chooseRate (bank s)*M.endCenter=M.anchor) ∧
      adjacency M.prior M.chooseRate M.density M.b M.q=M.hits := by
  constructor
  · intro s
    cases s <;> rw [M.rates] <;> rfl
  · unfold adjacency hits baseSize
    rw [M.rates]
    simp only [before,Rat.pow_one]
    have e := M.terminals
    grind only

private theorem bare_unit (w d : Rat) : bare w d 1 1=w⁻¹ := by
  simp [Chain.lockPrice,Rat.div_def,Rat.pow_succ,Rat.pow_zero]
private theorem one_unit (w d : Rat) : one w d 1 1=(w*d)⁻¹ := by
  simp [Chain.lockPrice,Rat.div_def,Rat.pow_succ,Rat.pow_zero]
private theorem two_unit (w d : Rat) : two w d 1 1=((w*d)*(w*d))⁻¹ := by
  simp [Chain.lockPrice,Rat.div_def,Rat.pow_succ,Rat.pow_zero]
  grind only

theorem slot_nominal :
    ((2*M.q:Nat):Rat)*bare M.weight M.density 1 1+
      one M.weight M.density 1 1*M.hits=M.slotCharge := by
  rw [bare_unit,one_unit,Rat.inv_mul_rev]
  have e := Rat.inv_mul_cancel M.density (Rat.ne_of_gt M.dn)
  unfold slotCharge hits
  rw [Rat.div_def,Rat.natCast_mul,Rat.natCast_ofNat]
  grind only

theorem vacancy_survives : (1-M.slotCharge)*M.vacancy=M.openFinal := by
  have w0 := Rat.ne_of_gt M.weight_pos
  have b0 := Rat.ne_of_gt M.b0
  have a := Rat.div_mul_cancel (a:=6*(M.q:Rat)) w0
  have h := M.terminals
  have eq : (M.slotCharge*M.vacancy)*(2*(M.b:Rat))=6*(M.q:Rat) := by
    unfold slotCharge
    change _ * _ = _ at a
    have e : 6*(M.q:Rat) / M.weight * M.weight =
        (6*(M.q:Rat) / M.weight * M.vacancy)*(2*(M.b:Rat)) := by
      unfold weight
      grind only
    rwa [←e]
  have eq' : (3*M.terminal)*(2*(M.b:Rat))=6*(M.q:Rat) := by grind only
  have eq0 := eq.trans eq'.symm
  have pos : 0<(2:Rat)*(M.b:Rat) := Rat.mul_pos (by decide) M.b0
  have x : M.slotCharge*M.vacancy=3*M.terminal := Rat.le_antisymm
    (Rat.le_of_mul_le_mul_right (by rw [eq0]; exact Rat.le_refl) pos)
    (Rat.le_of_mul_le_mul_right (by rw [eq0]; exact Rat.le_refl) pos)
  unfold vacancy at *
  grind only


theorem edge_nominal :
    one M.weight M.density 1 1*(2*(M.anchor+M.vacancy*M.terminal*(M.j:Rat)))+
      two M.weight M.density 1 1*(2*(M.hits*(M.vacancy*M.vacancy*(M.j:Rat))))=M.edgeCharge := by
  rw [one_unit,two_unit]
  unfold edgeCharge anchor endCenter hits terminal weight
  simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
  have bp := Rat.mul_inv_cancel (M.b:Rat) (Rat.ne_of_gt M.b0)
  have fp := Rat.mul_inv_cancel M.vacancy (Rat.ne_of_gt M.vacancy_pos)
  have dp := Rat.mul_inv_cancel M.density (Rat.ne_of_gt M.dn)
  have twoEq : (2:Rat)⁻¹=1/2 := by decide +kernel
  have pair : (2:Rat)⁻¹ * 2=1 := by decide +kernel
  grind only

end Nominal

end BHPT.PathCase.StageG.Arm
