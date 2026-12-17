module
public import BHPT.CoinTail
public import BHPT.CoinEvent

@[expose] public section

namespace BHPT.Nibble

open Coins

structure TailScale where
  scale : Rat
  error : Rat
  order : Nat
  scale0 : 0≤scale
  error0 : 0≤error
  order0 : 0<order

def TailScale.cost (q : TailScale) : Rat :=
  (1+q.scale*(q.error/(q.order:Rat)))^q.order

def TailScale.loss (q : TailScale) : Rat := 2/q.cost

theorem TailScale.bound {α : Type} [DecidableEq α] (q : TailScale)
    (p : α→Rat) (L : List α) (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (f : (α→Bool)→Rat) (d : α→Rat) (width : ∀ a∈L,HasWidth f a (d a))
    (jump : ∀ a∈L,q.scale*d a≤1/2)
    (var : (L.map fun a => 2*(q.scale*d a)*(q.scale*d a)*p a).sum≤1/2) :
    expectation p L (upperEvent f (expectation p L f) q.error)≤q.loss := by
  have b := bernoulli_differences p L nd f d law width q.scale q.error q.scale0 q.error0
    q.order q.order0 jump var
  have orderPos : 0<(q.order:Rat) := Rat.natCast_pos.mpr q.order0
  have errDiv : 0≤q.error/(q.order:Rat) := Rat.mul_nonneg q.error0
    (Rat.le_of_lt (Rat.inv_pos.mpr orderPos))
  have pp := Rat.mul_nonneg q.scale0 errDiv
  have h : 0<q.cost := Rat.pow_pos (by grind)
  change q.cost*expectation p L (upperEvent f (expectation p L f) q.error)≤2 at b
  have exact' : q.loss*q.cost=2 := Rat.div_mul_cancel (Rat.ne_of_gt h)
  exact Rat.le_of_mul_le_mul_right
    (by simpa only [Rat.mul_comm (expectation p L _),exact'] using b) h

end BHPT.Nibble
