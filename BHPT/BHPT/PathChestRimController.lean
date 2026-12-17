module
public import BHPT.PathChestRimOptions

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

def stages (v : Data b) (k : Nat) := unit (width v) k

structure Supply (v : Data b) (Z : List (Fin b)) (ε g d : Rat) (k : Nat) : Prop where
  orders : Floor v.p (width v) (debitSize v ε g d) k
  next : Z ⊆ v.I
  cut : bank v Z ε g ≤ 300*stages v k
  leases : 2000*stages v k + dualCost v ε g*fanCost v ε g ≤
    (2000*stages v k)*(100*stages v k)
  count : 6*v.O.length*v.I.length < 2^(100*stages v k)

def calm (v : Data b) (Y : ArcStock b) (k : Nat) :=
  Monitor.Safe (watch Y v.I) (2000*stages v k) (rent Y v.I (2000*stages v k)) (monitors v)
    (300*stages v k)

theorem begin_calm (w : Supply v Z ε g d k) (q : Cleared v D ε Y) (s : Split v)
    (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) :
    calm v Y k (sites v.O) [] := by
  have pos : 0 < stages v k := w.orders.pos
  refine Monitor.safe_start (h:=250*stages v k) (q:=100*stages v k) (by omega)
    (by omega) _ _ _ _ (fun t ht => Nat.le_trans (fee_limit q s a rate ht _) w.leases) ?_
  rw [monitor_length]
  have step := Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) (100*stages v k)
  have cost : 0 < 3^(100*stages v k) := Nat.pow_pos (by decide)
  have bound := Nat.mul_lt_mul_of_pos_left w.count cost
  refine Nat.lt_of_lt_of_le bound (Nat.le_trans (Nat.mul_le_mul_right _ step) ?_)
  rw [←Nat.pow_mul,←Nat.pow_add]
  exact Nat.le_of_eq (by congr 1;omega)

theorem denial_union {r : Bool} {z t : Fin b} :
    (!legal Z R x (question r z t).1 (question r z t).2) →
    (decide (t ∈ Z) || decide (middle x (question r z t) ∈ R)) := by
  cases r <;> simp [legal,question,protectedCut] <;> grind

theorem calm.limit (w : Supply v Z ε g d k) (q : Cleared v D ε Y) (s : Split v)
    (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) (hx : x ∈ sites v.O)
    {todo : List (Site b)} (h : calm v Y k todo R) {r : Bool} {z : Fin b}
    (hz : z ∈ wing Y v.I x r) :
    (wing Y v.I x (!r)).countP
      (fun t => !legal Z R x (question r z t).1 (question r z t).2) ≤ 2*(300*stages v k) := by
  have hint : (x,r,z) ∈ monitors v := monitor_iff.mpr ⟨hx,wing_point hz⟩
  have prior := Monitor.Safe.below h hint
  have active := price_used (Y:=Y) (R:=R) (x:=x) (z:=z) (r:=r)
    (List.nodup_append.mp s.simple).1
  have reserve := Nat.le_trans (cut_price q a rate hx s w.next (!r)) w.cut
  let A := wing Y v.I x (!r)
  calc
    _ ≤ A.countP (fun t => decide (t ∈ Z) || decide (middle x (question r z t) ∈ R)) := by
      apply List.countP_mono_left
      intro t _ ht
      exact denial_union ht
    _ ≤ _ := Nat.le_trans (count_either A _ _) (by unfold A;omega)

end BHPT.PathCase.Engine.Clear
