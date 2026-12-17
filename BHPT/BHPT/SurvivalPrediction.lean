module
public import BHPT.NibbleRead
public import BHPT.ProductDrift

@[expose] public section

namespace BHPT.Nibble

open Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem Box.abs_self (a : Rat) : Box a a.abs := by
  by_cases q : 0≤a
  · rw [Rat.abs_of_nonneg q]
    exact ⟨by grind,Rat.le_refl⟩
  · rw [Rat.abs_of_nonpos (by grind)]
    exact ⟨by grind,by grind⟩

theorem sum_box (L : List α) (f g : α→Rat) (h : ∀ t∈L, Box (f t) (g t)) :
    Box (L.map f).sum (L.map g).sum := by
  induction L with
  | nil => exact ⟨by grind,Rat.le_refl⟩
  | cons t L ih =>
    exact (h t (List.mem_cons_self ..)).add (ih (fun z hz => h z (List.mem_cons_of_mem t hz)))

/-- The active-row stock in Potential-nibble is a sum of these support
tests, each with its own signed coefficient. The expected correction pays
only the common mark addresses, with no independence between summands. -/
theorem survival_prediction (S : State G) (T : List (SurvivalTerm v)) (k : Nat)
    (mark : Fin m→Rat) (s b : Rat) (s0 : 0<s) (b0 : 0≤b)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (fixed : ∀ t∈T, t.1.Nodup ∧ t.1.length=k ∧ ∀ x∈t.1,S.active x=true)
    (rows : ∀ t∈T,∀ x∈t.1, ((markedPositions S [x]).map mark).sum≤1-s)
    (pairs : ∀ t∈T,∀ x∈t.1,∀ y∈t.1,x≠y →
      pairMass (List.finRange m) (addressIncidence S) mark x y≤b) :
    Box (expectation (roundLaw S mark s) (addresses v m) (survivalScore S T) -
      s^k*(T.map Prod.snd).sum)
      ((T.map fun t => t.2.abs).sum*((k:Rat)*(k:Rat)*(k:Rat)*b)) := by
  let p := roundLaw S mark s
  let L := addresses v m
  let hit (t : SurvivalTerm v) (ω : Address v m→Bool) :=
    indicator (t.1.all (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x))))
  let C := (k:Rat)*(k:Rat)*(k:Rat)*b
  have c0 : 0≤C := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg) b0
  have a t (ht : t∈T) : Box (expectation p L (hit t)-s^k) C := by
    obtain ⟨nd,len,ac⟩ := fixed t ht
    have q := calibrated_joint_survival S t.1 nd ac mark s b s0 b0 law (rows t ht) (pairs t ht)
    change 0≤expectation p L (hit t)-s^t.1.length ∧
      expectation p L (hit t)-s^t.1.length≤((t.1.length:Nat):Rat)*((t.1.length:Nat):Rat)*
        ((t.1.length:Nat):Rat)*b at q
    rw [len] at q
    exact ⟨by have h := q.1; grind,q.2⟩
  have exchange : expectation p L (survivalScore S T) =
      (T.map fun t => t.2*expectation p L (hit t)).sum := by
    change expectation p L (fun ω => (T.map fun t => t.2*hit t ω).sum)=_
    rw [expectation_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    exact exp_scale p L (hit t) t.2
  have e : expectation p L (survivalScore S T)-s^k*(T.map Prod.snd).sum =
      (T.map fun t => t.2*(expectation p L (hit t)-s^k)).sum := by
    rw [exchange,← rat_sum_map_scale T (fun t : SurvivalTerm v => t.2) (s^k),←rat_sum_map_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    grind
  have ul := sum_box T (fun t => t.2*(expectation p L (hit t)-s^k)) (fun t => t.2.abs*C)
    (fun t ht => (Box.abs_self t.2).mul (a t ht))
  have cs : (T.map fun t => t.2.abs*C).sum=(T.map fun t => t.2.abs).sum*C := by
    have eq : (fun t : SurvivalTerm v => t.2.abs*C)=(fun t => C*t.2.abs) := funext (fun t => Rat.mul_comm ..)
    rw [eq,rat_sum_map_scale,Rat.mul_comm]
  rw [cs] at ul
  change Box (expectation p L (survivalScore S T)-s^k*(T.map Prod.snd).sum)
      ((T.map fun t => t.2.abs).sum*C)
  rw [e]
  exact ul

end BHPT.Nibble
