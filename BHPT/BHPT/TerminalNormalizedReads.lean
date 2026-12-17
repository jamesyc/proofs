module
public import BHPT.TerminalProtectedHost

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {α : Type} [DecidableEq α]

/-- Finite bridge between exact raw read charges and normalized
polynomial-size simultaneous sampling. -/
def normalized_read_exposure (p : α→Rat) (L : List α)
    (T : List (RangedRead α)) (v : Nat) (v0 : 0<v)
    (A B : Rat) (A0 : 0≤A) (B0 : 0≤B)
    (p1 : ∀ a∈L,p a≤1)
    (each : ∀ a∈L,addressWidth T a≤A)
    (total : rangeTotal L T≤B*(v:Rat)) :
    ExposureBound L p ((v:Rat)⁻¹) (A+A*B)
      (fun ω => (v:Rat)⁻¹*scoreOf T ω) := by
  let q : Rat := (v:Rat)⁻¹
  have vp : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have q0 : 0≤q := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  refine ⟨fun a => q*addressWidth T a, ?_, ?_⟩
  · intro a ha
    have w := read_score_spread T a
    have aAB : A≤A+A*B := by have h := Rat.mul_nonneg A0 B0; grind
    have h : q*addressWidth T a≤q*(A+A*B) :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (each a ha) aAB) q0
    refine ⟨fun ω => ?_,by change q*addressWidth T a≤(A+A*B)*q; rwa [Rat.mul_comm q (A+A*B)] at h⟩
    have o := w ω
    exact ⟨by have e := Rat.mul_le_mul_of_nonneg_left o.1 q0; grind,
      by have e := Rat.mul_le_mul_of_nonneg_left o.2 q0; grind⟩
  · have bound (a : α) (ha : a∈L) :
        p a*(q*addressWidth T a)*(q*addressWidth T a) ≤
        (q*q*A)*addressWidth T a := by
      let W := addressWidth T a
      have w0 : 0≤W := address_width_nonneg T a
      have b : p a*(q*W)*(q*W)≤(q*W)*(q*W) := by
        have r := Rat.mul_le_mul_of_nonneg_right (p1 a ha) (Rat.mul_nonneg q0 w0)
        rw [Rat.one_mul] at r
        exact Rat.mul_le_mul_of_nonneg_right r (Rat.mul_nonneg q0 w0)
      have r := Rat.mul_le_mul_of_nonneg_left (each a ha) (Rat.mul_nonneg (Rat.mul_nonneg q0 q0) w0)
      exact Rat.le_trans b (by change _≤q*q*A*W; grind)
    have r := rat_sum_map_le L _ _ bound
    rw [rat_sum_map_scale,exact_width_double_count] at r
    have z := Rat.mul_le_mul_of_nonneg_left total (Rat.mul_nonneg (Rat.mul_nonneg q0 q0) A0)
    have norm : q*(v:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt vp)
    have h := Rat.le_trans r z
    change _≤(A+A*B)*q
    have eq : q*q*A*(B*(v:Rat))=(q*(v:Rat))*(q*(A*B)) := calc
      _ = q*(q*(A*(B*(v:Rat)))) := by simp only [Rat.mul_assoc]
      _ = q*(q*((v:Rat)*(A*B))) := by
        rw [Rat.mul_comm B (v:Rat),←Rat.mul_assoc A (v:Rat) B,Rat.mul_comm A (v:Rat),Rat.mul_assoc (v:Rat)]
      _ = q*((v:Rat)*(q*(A*B))) := by
        rw [←Rat.mul_assoc q (v:Rat) (A*B),Rat.mul_comm q (v:Rat),Rat.mul_assoc (v:Rat)]
      _ = _ := (Rat.mul_assoc _ _ _).symm
    rw [eq,norm,Rat.one_mul,Rat.mul_comm q (A*B)] at h
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (by grind : A*B≤A+A*B) q0)

end BHPT.TerminalMoments
