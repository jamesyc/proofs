module
public import BHPT.PathChestSpread

@[expose] public section

/-! Real weighted triangles at all roles. This is the exact
fractional step before rounding on directed-edge resources. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat} {v : Data b} {M : List (Fin b)} {u d k e l : Rat}
  {P : Pages b} {Q : Volume b} {IO OI : Sheets b}

structure Fractional (v : Data b) (k l : Rat) (IO OI : Sheets b)
    (P : Pages b) (Q : Volume b) : Prop where
  target : Projection v.I v.O (sideValue v.E) (takeOut v IO) (takeIn v OI) P Q
  crossing : ∀ c, ∀ z ∈ v.I, ∀ x ∈ v.O, ∀ y ∈ v.O,
    AtRate v k l true (boundary v.E c z x y) (P c z x y)
  outside : ∀ x ∈ v.O, ∀ y ∈ v.O, ∀ z ∈ v.O,
    AtRate v k l false (boundary v.E .x x y z) (Q x y z)

theorem combine (p : Rates v k) (q : Adequate v M u d)
    (f : AllFaces v.E v.I v.O (errOO v) (errIO v IO) (errOI v OI) e u P Q)
    (e0 : 0 ≤ e) (low : 2*finalRate e u < 1) :
    Fractional v k (finalRate e u) IO OI
      (combineInner (baseIn v) P) (combineOuter (baseOut v) Q) := by
  have a := star_nonneg e0 q.density
  have z := last_nonneg e0 q.density
  refine ⟨Projection.restore f.project,?_,?_⟩
  · intro c z' hz x hx y hy
    have w := f.crossing.entry c z' hz
    have n := (w.small x hx y hy).scale (mass0 v.O)
    rw [anchored _ q.op] at n
    exact within p q low (w.edges x hx y hy) (n.absorb (by unfold finalRate;grind)) true
  · intro x hx y hy z' hz
    have off : boundary v.E .x x y z' ≠ true → Q x y z' = 0 := by
      intro no
      exact f.outside.fits x hx y hy z' hz (fun g => no ((present_iff _ _ _ _).mpr g))
    have w := f.outside.bound x hx y hy z' hz
    exact within p q low off (w.absorb (by unfold finalRate;grind)) false

theorem rate_nonneg (d0 : 0 ≤ d) (k0 : 0 ≤ k) (e0 : 0 ≤ e) :
    0 ≤ rateError e d k := by
  have z := Rat.mul_nonneg d0 k0;unfold rateError;grind

theorem given_vacancies (p : Rates v k) (q : Adequate v M u d)
    (s : Corrected v e IO OI) (bal : FullBalance v.E v.I v.O)
    (e0 : 0 ≤ e) (low : 2*finalRate (rateError e d k) u < 1) :
    ∃ U W, Fractional v k (finalRate (rateError e d k) u) IO OI U W := by
  have nz := rate_nonneg q.budget (Rat.le_of_lt p.pos) e0
  obtain ⟨P,Q,f⟩ := all_faces q.legal q.richO q.i q.o q.op q.half
    q.density nz (rates_bound p q s bal e0)
  exact ⟨_,_,combine p q f nz low⟩

def gap (d u : Rat) := 36*d*(u*u)
def triangleGap (d u k : Rat) := finalRate (rateError (gap d u) d k) u

theorem gap_zero (d0 : 0 ≤ d) (up : 0 ≤ u) : 0 ≤ gap d u :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) d0) (Rat.mul_nonneg up up)

theorem triangleGap_zero (d0 : 0 ≤ d) (up : 0 ≤ u) (kp : 0 ≤ k) :
    0 ≤ triangleGap d u k :=
  final_nonneg (rate_nonneg d0 kp (gap_zero d0 up)) up

theorem fractional (p : Rates v k) (q : Adequate v M u d)
    (bal : FullBalance v.E v.I v.O) (low : 2*triangleGap d u k < 1) :
    ∃ IO OI U W, Corrected v (gap d u) IO OI ∧
      Fractional v k (triangleGap d u k) IO OI U W := by
  obtain ⟨R,S,h⟩ := correct q
  obtain ⟨U,W,m⟩ := given_vacancies p q h bal (gap_zero q.budget q.density) low
  exact ⟨R,S,U,W,h,m⟩

end BHPT.PathCase.Engine.Vacancy
