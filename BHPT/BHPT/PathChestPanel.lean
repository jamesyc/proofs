module
public import BHPT.PathChestExpense

@[expose] public section

/-! A single current level of the directed graph, with its
actual fractional edge targets strictly between zero and one on
the crossing edges. The threshold is an explicit natural number. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b a m k t R : Nat} {E A T : ArcStock b} {M I O V : List (Fin b)}
  {p ρ d : Rat} {v : Data b}

theorem layer_small (q : Layer E a m p d M I O) (h : 6 ≤ a) :
    2*mass I ≤ mass O := by
  have y := Nat.le_trans (Nat.mul_le_mul_right I.length h) q.step.upper
  have s := q.step.split
  have z := Rat.natCast_le_natCast.mpr (show 2*I.length ≤ O.length by omega)
  rwa [Rat.natCast_mul,Rat.natCast_ofNat] at z

theorem valid_rate (q : Layer E a m p d M I O) (h : 6 ≤ a)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ k*p) (save : 2*ρ ≤ 1) :
    Rates ⟨T,I,O,p,ρ⟩ (orderDensity k) := by
  have z : 0 < p := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.natCast_nonneg (a:=k))
    rw [Rat.mul_zero];grind
  refine ⟨z,hp.2,?_,layer_small q h,save⟩
  change 1 ≤ ((k*k:Nat):Rat)*(p*p)
  rw [Rat.natCast_mul]
  have v := Rat.mul_le_mul_of_nonneg_right thick (show 0 ≤ k*p by grind)
  grind

theorem enough (big : precision k R ≤ t) : reciprocalBound k * (3*(t:Rat)⁻¹) ≤ 1 := by
  have tp := Rat.natCast_pos.mpr (precision_basic big).1
  have h := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (precision_basic big).2)
    (Rat.le_of_lt (Rat.inv_pos.mpr tp))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt tp),Rat.natCast_mul,Rat.natCast_ofNat] at h
  unfold reciprocalBound;grind

def levelGap (k t : Nat) := gap (3*(t:Rat)⁻¹) (reciprocalBound k)

def levelFee (k t : Nat) :=
  triangleGap (3*(t:Rat)⁻¹) (reciprocalBound k) (orderDensity k)

structure Panel (v : Data b) (k t : Nat) (IO OI : Sheets b)
    (U : Pages b) (W : Volume b) : Prop where
  crossing : Corrected v (levelGap k t) IO OI
  density : Fractional v (orderDensity k) (levelFee k t) IO OI U W
  lower : levelGap k t < v.ρ
  upper : v.ρ + levelGap k t < 1

theorem pay_gap (big : precision k R ≤ t)
    (pos : ((R+3:Nat):Rat)*ρ > 1) (save : 2*ρ ≤ 1) :
    levelGap k t < ρ ∧ ρ+levelGap k t < 1 := by
  have g := (penalties big).1
  have y : levelGap k t < ρ := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.natCast_nonneg (a:=R+3))
    unfold levelGap;grind
  exact ⟨y,by grind⟩

theorem build_panel (q : Layer E a m p d M I O)
    (h : 6 ≤ a) (pos : 0 < m) (big : precision k R ≤ t)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ k*p)
    (rho : ((R+3:Nat):Rat)*ρ > 1) (save : 2*ρ ≤ 1)
    (ok : Valid T) (nd : T.Nodup) (balance : Balanced T)
    (core : onCore (sites M) T)
    (left : Regular T M I p (3*(t:Rat)⁻¹))
    (right : Regular T M O p (3*(t:Rat)⁻¹)) :
    ∃ IO OI U W, Panel ⟨T,I,O,p,ρ⟩ k t IO OI U W := by
  have r0 : 0 < ρ := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.natCast_nonneg (a:=R+3))
    rw [Rat.mul_zero];grind
  have r : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨Rat.le_of_lt r0,by grind⟩
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (precision_basic big).1))
  have z := current q (by omega) pos ok left right hp thick r
    (Rat.mul_nonneg (by decide) p0) (enough big)
  have full := linear_balance ok nd balance core q.simple q.step.part
  obtain ⟨IO,OI,U,W,l,m'⟩ := fractional (valid_rate q h hp thick save) z full (stable big)
  have y := pay_gap big rho save
  exact ⟨IO,OI,U,W,l,m',y.1,y.2⟩

theorem first_panel (q : Vortex E a m t p (List.finRange b) I O V A T)
    (h : 6 ≤ a) (pos : 0 < m) (big : precision k R ≤ t)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ k*p)
    (rho : ((R+3:Nat):Rat)*ρ > 1) (save : 2*ρ ≤ 1) :
    ∃ IO OI U W, Panel ⟨T,I,O,p,ρ⟩ k t IO OI U W := by
  obtain ⟨v,n,s⟩ := q.openGraph.rest
  exact build_panel q.first h pos big hp thick rho save v n s
    (fun _ _ => ⟨at_site.mpr (List.mem_finRange _),at_site.mpr (List.mem_finRange _)⟩)
    q.currentInner q.currentOuter

end BHPT.PathCase.Engine.Vacancy
