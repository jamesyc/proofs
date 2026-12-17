module
public import BHPT.AtomBulkFinishSignal

@[expose] public section

/-! # Relative loss on the pin wire

The raw range of a normalized pin test can grow with reciprocal pin
demand. The deterministic bias in the internal matching is charged
against the pin's own dyadic intensity, not the unit upper bound.
The latter would incorrectly multiply a fixed tolerance by a
polylogarithmic factor.
-/

namespace BHPT.AtomPrep.PinMerge.BulkWire
open Coins Nibble PinColor
variable {v g c : Nat} (P : BulkPaint v g c)

/-- Forecast with both protection bits enabled, or one for an
ordinary color occurrence. -/
def allow : BulkWire v g c→Rat
  | color _ _ => 1
  | pin _ _ t _ => P.bank.forecast P.rounds t (fun _ => true)

theorem early_limit (k : BulkKeep v g) (x : BulkWire v g c) :
    (early P x).eval k≤allow P x := by
  cases x with
  | color a b => exact (early_unit P (.color a b) k).2
  | pin a b t role =>
    change P.bank.forecast P.rounds t k≤P.bank.forecast P.rounds t (fun _ => true)
    unfold PinBank.forecast PinColor.forecast
    apply rat_sum_map_le
    intro e _
    cases  k (left e) && k (right e)
    · change copyFrequency (2^P.rounds) 0≤copyFrequency (2^P.rounds) (P.bank.scale*P.bank.mass e)
      unfold copyFrequency
      rw [copyZero,show ((0:Nat):Rat)=0 by rfl,Rat.div_def,Rat.zero_mul]
      exact Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))))
    · exact Rat.le_refl

theorem allow_nonneg (x : BulkWire v g c) : 0≤allow P x :=
  Rat.le_trans (early_unit P x (fun _ => true)).1 (early_limit P (fun _ => true) x)

theorem pin_mean (p : Rat) (u : P.keepRate=fun _ => p)
    (a : NativePort v g) (b : Fin c) (t : BulkLine v g→Bool) (role : ∀ x,t x=true→touch a x) :
    prediction P (.pin a b t role)=p*p*allow P (.pin a b t role) := by
  unfold prediction
  rw [u]
  exact forecast_mean P.bank.lines (2^P.rounds) p (fun e => P.bank.scale*P.bank.mass e) t
    (allNativePorts v g) (addresses_nodup ..) (fun x _ => address_mem x)

variable (d : Nat) (k : BulkKeep v g)
  (s lo e : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
  (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
  (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)

include s0 s1 lo0 lo1 e0 gain in
theorem mid_limit (w : BulkWire v g c) :
    Box (midMean P d k s w) (allow P w) ∧
    Box (midMean P d k s w-(early P w).eval k) (e*allow P w) := by
  have m0 := (midMean_unit P d k s s0 s1 w).1
  have t0 := allow_nonneg P w
  have b : -(allow P w)≤midMean P d k s w := by grind
  cases w with
  | color u j =>
    refine ⟨⟨b,(midMean_unit P d k s s0 s1 (.color u j)).2⟩,?_⟩
    rw [allow,Rat.mul_one]
    exact midMean_close P d k s lo e s0 s1 lo0 lo1 e0 gain _
  | pin u j f h =>
    have ex x y hx hy : Share x y := (share_iff x y).mpr ⟨u,h x hx,h y hy⟩
    have r := P.bank.occupancy_forecast P.rounds d s s0 s1 lo lo0 lo1 f ex k
    have q0 := P.bank.forecast_nonneg P.rounds f k
    have q1 : P.bank.forecast P.rounds f k≤allow P (.pin u j f h) :=
      early_limit P k (.pin u j f h)
    have t := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right gain q0) r.1
    refine ⟨⟨b,Rat.le_trans r.2 q1⟩,?_⟩
    change Box (P.bank.conditionalOccupancy P.rounds d s f k-P.bank.forecast P.rounds f k) _
    have T := Rat.mul_le_mul_of_nonneg_left q1 e0
    have a := r.2
    have q := Rat.mul_nonneg e0 t0
    exact ⟨by grind,by grind⟩

include s0 s1 lo0 lo1 e0 gain in
theorem product_bound (L : List (BulkWire v g c)) :
    let f := midMean P d k s
    let g := fun w => (early P w).eval k
    let a := (L.map (allow P)).prod
    Box (L.map f).prod a ∧ Box ((L.map f).prod-(L.map g).prod) ((L.length:Rat)*a*e) := by
  dsimp only
  induction L with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul,Rat.sub_self]
    exact ⟨⟨by decide,Rat.le_refl⟩,⟨by decide,Rat.le_refl⟩⟩
  | cons w L ih =>
    have h := mid_limit P d k s lo e s0 s1 lo0 lo1 e0 gain w
    have lo := (early_unit P w k).1
    have up := early_limit P k w
    have f : Box ((early P w).eval k) (allow P w) := ⟨by grind,up⟩
    have q := (h.2.mul ih.1).add (f.mul ih.2)
    simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    refine ⟨h.1.mul ih.1,?_⟩
    let A := (L.map (midMean P d k s)).prod
    let B := (L.map fun v => (early P v).eval k).prod
    let C := (L.map (allow P)).prod
    have t : midMean P d k s w*A-(early P w).eval k*B =
        (midMean P d k s w-(early P w).eval k)*A+(early P w).eval k*(A-B) := by grind
    have r : ((L.length:Rat)+1)*(allow P w*C)*e=
        e*allow P w*C+allow P w*((L.length:Rat)*C*e) := by grind
    rw [t,r]
    exact q

end BHPT.AtomPrep.PinMerge.BulkWire
