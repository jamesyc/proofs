module
public import BHPT.SmallCoreExceptionalDonorOmissions
public import BHPT.SmallCoreExceptionalDonorDated

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {g w : Nat}

/-- Account for each omitted original move once, separating the two
genuinely different obstructions: a terminal pair owner or a paid
contact to the move's precharged donor parent. -/
theorem omitted_heavy_weight_budget {τ : Type} (misses : List τ)
    (owner : τ→Fin g) (parent : τ→Fin w) (price : τ→Nat)
    (pairSide : τ→Bool) (old : τ→HeavyPairBook g (Fin w))
    (B : HeavyPairBook g (Fin w)) (M : DonorMeters w) {m p : Nat} (ok : M.Caps m p)
    (E : List (Edge w)) (dn : E.Nodup) (W : List (Fin w)) (x : Fin w)
    (rows cols Q : Nat)
    (rCap : ∀ i,(B.atGuest i).length≤rows) (cCap : ∀ y,(guestAt B y).length≤cols)
    (pBudget : 10000*((cols+(cols*rows)*cols)*Q)≤m*m)
    (dBudget : 10000000000*(targetsInto E W x).length≤m)
    (pair : ∀ t∈misses,pairSide t=true→x∈(old t).atGuest (owner t) ∨ x∈(old t).pairBan (owner t))
    (same : ∀ t∈misses,∀ i,(old t).atGuest i⊆B.atGuest i)
    (perGuest : ∀ i,mass (misses.filter pairSide) (fun t=>if owner t=i then price t else 0)≤Q)
    (debit : ∀ t∈misses,pairSide t=false→Orientation.name (x,parent t)∈E.map Subtype.val ∧ parent t∈W)
    (precharge : ∀ y,mass (bucket (misses.filter (fun t=>!pairSide t)) parent y) price≤
      forestLoad M.selectedChildren y) :
    1000*mass misses price≤m*m := by
  let C := misses.filter pairSide
  let D := misses.filter (fun t=>!pairSide t)
  have h₁ := original_blocked_prefix_mass B old C owner price x rows cols Q rCap cCap
    (fun t h=>pair t (List.mem_filter.mp h).1 (List.mem_filter.mp h).2)
    (fun t h=>same t (List.mem_filter.mp h).1) perGuest
  have h₂ := named_donor_obstruction D parent price E dn W x M ok precharge
    (fun t h=>debit t (List.mem_filter.mp h).1 (by have v := (List.mem_filter.mp h).2; cases e : pairSide t <;> simp_all))
  have c := Nat.le_trans (Nat.mul_le_mul_left 10000 h₁) pBudget
  have d2 : 10000*mass D price≤2*(m*m) := by
    have b := Nat.mul_le_mul_left 10000 h₂
    have d := Nat.mul_le_mul_right (2*m) dBudget
    have u : 10000*((targetsInto E W x).length*(2000000*m))=
        (10000000000*(targetsInto E W x).length)*(2*m) := by
      rw [show (2000000:Nat)=2*1000000 by decide,
        show (10000000000:Nat)=10000*1000000 by decide]
      ac_rfl
    rw [u] at b
    exact Nat.le_trans b (Nat.le_trans d (Nat.le_of_eq (by ac_rfl)))
  have q := mass_split misses pairSide price
  change mass C price+mass D price=mass misses price at q
  omega

end BHPT.SmallCore.ExceptionalSelected
