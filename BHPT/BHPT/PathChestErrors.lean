module
public import BHPT.PathChestBaseline

@[expose] public section

/-! Size, support and circulation of all nine deterministic
edge deficits. The vacancy estimate is counted once. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat} {v : Data b} {M : List (Fin b)} {u d k e : Rat} {IO OI : Sheets b}

def errOO (v : Data b) :=
  diff (sideValue v.E) (fibreOO v.I v.O (baseIn v) (baseOut v))

def errIO (v : Data b) (IO : Sheets b) :=
  diff (takeOut v IO) (fibreIO v.O (baseIn v))

def errOI (v : Data b) (OI : Sheets b) :=
  diff (takeIn v OI) (fibreOI v.O (baseIn v))

theorem absent_OO {c : Role} {x y : Fin b} (no : contact v.E c c.next x y ≠ true) :
    errOO v c x y = 0 := by
  rw [errOO,diff,side_off no,raw_OO,sheet_empty no,sheet_empty no,
    Rat.add_zero,Rat.sub_self]

theorem missing_out (s : Corrected v e IO OI) {c : Role} {z x : Fin b}
    (hz : z ∈ v.I) (hx : x ∈ v.O) (no : contact v.E c c.next z x ≠ true) :
    errIO v IO c z x = 0 := by
  rw [errIO,diff,takeOut,side_off no,(s.first c).legal _ hz _ hx no,
    raw_IO,sheet_empty no,Rat.sub_self,Rat.sub_self]

theorem missing_in (s : Corrected v e IO OI) {c : Role} {z y : Fin b}
    (hz : z ∈ v.I) (hy : y ∈ v.O) (no : contact v.E c.prev c.prev.next y z ≠ true) :
    errOI v OI c z y = 0 := by
  rw [errOI,diff,takeIn,side_off no,(s.second c.prev).legal _ hy _ hz no,
    raw_OI,sheet_empty no,Rat.sub_self,Rat.sub_self]

def rateError (e d k : Rat) := e+2*(d*k)

theorem drift {r s t : Rat} (h : Small e (s-r)) (q : Small (d*k) (t-(1-r))) :
    Small (rateError e d k) (1-s-t) := by
  rcases h with ⟨a,b'⟩;rcases q with ⟨c,f⟩;unfold rateError
  constructor <;> grind

theorem rates_bound (p : Rates v k) (q : Adequate v M u d)
    (s : Corrected v e IO OI) (bal : FullBalance v.E v.I v.O) (e0 : 0 ≤ e) :
    Routed v.E v.I v.O (errOO v) (errIO v IO) (errOI v OI) (rateError e d k) := by
  have dk := Rat.mul_nonneg q.budget (Rat.le_of_lt p.pos)
  have nz : 0 ≤ rateError e d k := by unfold rateError;grind
  refine ⟨(s.conservation bal).subtract (conserves v.I v.O (baseIn v) (baseOut v)),
    ?_,?_,?_,?_,?_⟩
  · intro c
    refine ⟨?_,fun _ _ _ _ off => absent_OO off⟩
    intro x hx y hy
    by_cases on : contact v.E c c.next x y
    · exact (p.centre_error q hx hy c on).absorb (by unfold rateError;grind)
    · rw [absent_OO on];exact Small.zero nz
  · intro c z hz x hx
    by_cases on : contact v.E c c.next z x
    · have a := (s.first c).band _ hz _ hx
      rw [on,Coins.indicator,ite_eq_left rfl,Rat.mul_one] at a
      rw [errIO,diff,takeOut,side_on on,raw_IO]
      exact drift a (p.first q (q.i hz) (q.o hx) on)
    · rw [missing_out s hz hx on];exact Small.zero nz
  · intro c z hz y hy
    by_cases on : contact v.E c.prev c.prev.next y z
    · have a := (s.second c.prev).band _ hy _ hz
      rw [on,Coins.indicator,ite_eq_left rfl,Rat.mul_one] at a
      rw [errOI,diff,takeIn,side_on on,raw_OI]
      exact drift a (p.first q (q.o hy) (q.i hz) on)
    · rw [missing_in s hz hy on];exact Small.zero nz
  · intro c z hz x hx no
    apply missing_out s hz hx
    rw [across];exact no
  · intro c z hz y hy no
    apply missing_in s hz hy
    rw [c.prev_next];exact no

end BHPT.PathCase.Engine.Vacancy
