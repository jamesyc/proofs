module
public import BHPT.PathChestFrozenMasks

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat} {z e : Rat}

structure GuestAmounts (t b j : Nat) (δ : Role → Rat) : Prop where
  duty : b ≤ fourth t*(δ .z*j)
  triple : b ≤ fourth t*(slots δ*δ .z*j)
  four : b ≤ fourth t*(slots δ*δ .z*δ .z*j)
  both : b ≤ fourth t*(slots δ*j)
  separate : b ≤ fourth t*(slots δ*slots δ*j)

theorem guest_amounts (h : Bounds t P Q b j r H) (u : ChestProfile b j r P Q p δ) :
    GuestAmounts t b j δ := by
  have z := t_ge_one h
  have w : 1 ≤ t*slots δ := u.free_floor h
  have g := guest_floor h
  have f := u.pending_floor h
  refine ⟨?_,?_,four_floor g w f f,?_,?_⟩
  · simpa only [Rat.mul_one] using four_floor g f z z
  · simpa only [Rat.mul_one] using four_floor g w f z
  · simpa only [Rat.mul_one] using four_floor g w z z
  · simpa only [Rat.mul_one] using four_floor g w w z

theorem census_projection (a : Bounds t P Q b j r H)
    (pr : ChestProfile b j r P Q p δ) (m : Measured F p δ z)
    (pay : Adequacy t H b (z+4)) (c : Census L F.pending F.forbidden δ e)
    (budget : e ≤ z+4) :
    F.FullMaskCounts t P Q r H := by
  have g := guest_amounts a pr
  have u : slots δ*Q = (P:Rat) := pr.free
  have v := pr.pending
  refine ⟨a,?_,m.incidence a pr pay,?_,?_,?_,?_⟩
  · intro x
    refine pay.band a.tpos g.duty ?_ ((c.duties x).grow budget)
    rw [Rat.natCast_mul,←v]
    grind only
  · intro t'
    refine pay.band a.tpos g.triple ?_ ((c.triple t').grow budget)
    simp only [Rat.natCast_mul]
    rw [←u,←v]
    grind only
  · intro t' x h k l
    refine pay.band a.tpos g.four ?_ ((c.four t' x h k l).grow budget)
    simp only [Rat.natCast_mul]
    rw [←u,←v]
    grind only
  · intro v'
    refine pay.band a.tpos g.both ?_ ((c.two v').grow budget)
    rw [Rat.natCast_mul,←u]
    grind only
  intro v' w' h k l m'
  refine pay.band a.tpos g.separate ?_ ((c.disjoint v' w' h k l m').grow budget)
  simp only [Rat.natCast_mul]
  rw [←u]
  grind only

end BHPT.PathCase.StageG
