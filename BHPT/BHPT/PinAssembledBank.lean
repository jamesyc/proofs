module
public import BHPT.PinRawForecast

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {l r : Nat}

structure PinBank (l r : Nat) where
  lines : List (Line l r)
  mass : Line l r→Rat
  scale : Rat
  room : Rat
  mass_nonneg : ∀ e∈lines,0≤mass e
  scale_nonneg : 0≤scale
  room_limit : scale*room≤1
  row_room : ∀ a,(lines.map (fun e => if touch a e then mass e else 0)).sum≤room

abbrev PinBank.liveWeight (B : PinBank l r) (keep : Port l r→Bool) : Line l r→Rat :=
  restricted B.mass B.scale keep

theorem PinBank.live_nonneg (B : PinBank l r) (keep : Port l r→Bool) (e : Line l r) (he : e∈B.lines) :
    0≤B.liveWeight keep e := by
  unfold PinBank.liveWeight restricted
  split
  · exact Rat.mul_nonneg B.scale_nonneg (B.mass_nonneg e he)
  · exact Rat.le_refl

theorem PinBank.live_cap (B : PinBank l r) (keep : Port l r→Bool) (v : Port l r) :
    (B.lines.map (fun e => if touch v e then B.liveWeight keep e else 0)).sum≤1 := by
  have a : (B.lines.map (fun e => if touch v e then B.liveWeight keep e else 0)).sum≤
      (B.lines.map (fun e => B.scale*(if touch v e then B.mass e else 0))).sum := by
    apply rat_sum_map_le
    intro e he
    by_cases t : touch v e
    · simp only [ite_eq_left t,PinBank.liveWeight,restricted]
      split
      · exact Rat.le_refl
      · exact Rat.mul_nonneg B.scale_nonneg (B.mass_nonneg e he)
    · simp only [ite_eq_right t,Rat.mul_zero]
      exact Rat.le_refl
  rw [rat_sum_map_scale] at a
  exact Rat.le_trans a (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (B.row_room v) B.scale_nonneg) B.room_limit)

noncomputable def PinBank.prepared (B : PinBank l r) (n : Nat) (keep : Port l r→Bool) :
    ProtectedPlan n B.lines (B.liveWeight keep) :=
  Classical.choice (protected_full_plan n B.lines _ (B.live_nonneg keep) (B.live_cap keep))

noncomputable def PinBank.conditionalOccupancy (B : PinBank l r) (n d : Nat) (s : Rat)
    (T : Line l r→Bool) (keep : Port l r→Bool) : Rat :=
  chosenPinMean (B.prepared n keep) s d T

def PinBank.forecast (B : PinBank l r) (n : Nat) (T : Line l r→Bool) (keep : Port l r→Bool) : Rat :=
  PinColor.forecast B.lines (2^n) (fun e => B.scale*B.mass e) T keep

theorem PinBank.occupancy_forecast (B : PinBank l r) (n d : Nat) (s : Rat) (s0 : 0≤s) (s1 : s≤1)
    (lo : Rat) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (T : Line l r→Bool) (exclusive : ∀ a b,T a=true→T b=true→Share a b) (keep : Port l r→Bool) :
    ((2^n:Nat):Rat)*lo^n*B.forecast n T keep≤B.conditionalOccupancy n d s T keep ∧
      B.conditionalOccupancy n d s T keep≤B.forecast n T keep :=
  selected_mean_tracks_forecast (B.prepared n keep) T exclusive s s0 s1 d lo lo0 low

/-- A literal joint algorithm is run for each outer protection
sample. The initial coloring may be chosen arbitrarily in that
fiber; its potentially nonlocal choices do not enter this forecast. -/
theorem PinBank.outer_singleton_mean (B : PinBank l r) (n d : Nat) (s protectOpen : Rat)
    (s0 : 0≤s) (s1 : s≤1) (p0 : 0≤protectOpen) (p1 : protectOpen≤1)
    (lo : Rat) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (T : Line l r→Bool) (exclusive : ∀ a b,T a=true→T b=true→Share a b)
    (U : List (Port l r)) (nd : U.Nodup) (reads : forecastReads B.lines T ⊆ U) :
    let ideal := (protectOpen*protectOpen)*
      ((B.lines.filter T).map (fun e => copyFrequency (2^n) (B.scale*B.mass e))).sum
    let actual := expectation (fun _ => protectOpen) U (B.conditionalOccupancy n d s T)
    ((2^n:Nat):Rat)*lo^n*ideal≤actual ∧ actual≤ideal := by
  have law (a : Port l r) (_ : a∈U) : 0≤protectOpen ∧ protectOpen≤1 := ⟨p0,p1⟩
  have lo' := exp_mono (fun _ => protectOpen) U law
    (fun keep => ((2^n:Nat):Rat)*lo^n*B.forecast n T keep) (B.conditionalOccupancy n d s T)
    (fun keep => (B.occupancy_forecast n d s s0 s1 lo lo0 low T exclusive keep).1)
  have hi := exp_mono (fun _ => protectOpen) U law (B.conditionalOccupancy n d s T) (B.forecast n T)
    (fun keep => (B.occupancy_forecast n d s s0 s1 lo lo0 low T exclusive keep).2)
  rw [exp_scale] at lo'
  have e := PinColor.forecast_mean B.lines (2^n) protectOpen (fun e => B.scale*B.mass e) T U nd reads
  change expectation (fun _ => protectOpen) U (B.forecast n T)=_ at e
  rw [e] at lo' hi
  exact ⟨lo',hi⟩

end BHPT.AtomPrep.PinMerge
