module
public import BHPT.PathChestActiveRates

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

def room (g : Nat) : Rat := 70*((g:Rat)+1)

theorem room0 (g : Nat) : 0 ≤ room g := by
  have := Rat.natCast_nonneg (a:=g)
  unfold room; grind only

theorem side_rate_exact (hb : 2 ≤ b) (s : Bool) :
    sideRate L G s * b * (b:Rat) =
      2*(sideStock L G s:Rat) + sideRate L G s*b := by
  have h := ratio_value (a:=2*sideStock L G s) (show 0 < b*(b-1) from
    Nat.mul_pos (by omega) (by omega))
  have e : ((b-1:Nat):Rat)+1=b := by
    have y := congrArg (fun n : Nat => (n:Rat)) (show b-1+1=b by omega)
    simpa only [Rat.natCast_add,Rat.natCast_ofNat] using y
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at h
  unfold sideRate
  rw [show (ratio (2*sideStock L G s) (b*(b-1))*b)*b =
    (ratio (2*sideStock L G s) (b*(b-1))*b)*(((b-1:Nat):Rat)+1) by rw [e]]
  rw [Rat.mul_add,Rat.mul_one,Rat.mul_assoc,h]

structure UnitRates (L : SideLayout b) (G : Graph (hostOrder b)) (p : Rat) (g : Nat) : Prop where
  sides : ∀ s, 0 ≤ sideRate L G s ∧ sideRate L G s ≤ 1
  one : 0 ≤ crossRate L G ∧ crossRate L G ≤ 1
  small : 0 ≤ p ∧ 2*p ≤ 1
  side : ∀ s, Near (sideRate L G s*b) (2*p*b) (room g)
  cross : Near (crossRate L G*b) (p*b) (room g)

theorem surplus_cross (hb : 0 < b)
    (q : Surplus b j r g (sideStock L G) (crossStock L G)) :
    Near (crossRate L G*b) (pEdge b j r*b) (room g) := by
  have z := Rat.natCast_pos.mpr hb
  have h : crossRate L G*b*b = (crossStock L G:Rat) := by
    rw [crossRate,Rat.mul_assoc,←Rat.natCast_mul,ratio_value (Nat.mul_pos hb hb)]
  have e := p_exact (j:=j) (r:=r) hb
  have lo := Rat.natCast_le_natCast.mpr q.first
  have hi := Rat.natCast_le_natCast.mpr q.last
  have k := Rat.mul_nonneg (Rat.natCast_nonneg (a:=g)) (Rat.le_of_lt z)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at lo hi
  constructor <;> apply Rat.le_of_mul_le_mul_right _ z <;> unfold room <;> grind only


end BHPT.PathCase.StageG
