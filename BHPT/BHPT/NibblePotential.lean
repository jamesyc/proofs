module
public import BHPT.NibbleAcceptance

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def jumpSum (S : State G) (x : Fin v) (f : Fin m→Rat) (base : Rat) (ω : Address v m→Bool) : Rat :=
  ((List.finRange m).map fun e =>
    if x∈G.support e then (f e-base)*indicator (isolated S (fun f => ω (.inl f)) e) else 0).sum

def liveAfter (S : State G) (x : Fin v) (ω : Address v m→Bool) : Bool :=
  remaining S (fun e => ω (.inl e)) (fun u => ω (.inr u)) x

def potential (S : State G) (x : Fin v) (f : Fin m→Rat) (base ref : Rat) (ω : Address v m→Bool) : Rat :=
  if liveAfter S x ω then ref else base+jumpSum S x f base ω

theorem jump_zero_if_live (S : State G) {x : Fin v} (f : Fin m→Rat) (base : Rat)
    {ω : Address v m→Bool} (alive : liveAfter S x ω=true) : jumpSum S x f base ω=0 := by
  unfold jumpSum
  have e : (List.finRange m).map (fun e =>
    if x∈G.support e then (f e-base)*indicator (isolated S (fun f => ω (.inl f)) e) else 0) =
      (List.finRange m).map (fun _ => (0:Rat)) := by
    apply List.map_congr_left
    intro e _
    by_cases h : x∈G.support e
    · have no : isolated S (fun f => ω (.inl f)) e=false := by
        cases he : isolated S (fun f => ω (.inl f)) e
        · rfl
        · have prop := (Bool.and_eq_true_iff.mp he).1
          have hit := swept_of_proposed prop h
          simp [liveAfter,remaining,hit] at alive
      simp [h,indicator,no]
    · simp [h]
  rw [e,rat_sum_const,Rat.mul_zero]

theorem potential_decompose (S : State G) (x : Fin v) (f : Fin m→Rat) (base ref : Rat)
    (ω : Address v m→Bool) :
    potential S x f base ref ω = ref+(base-ref)*(1-indicator (liveAfter S x ω))+jumpSum S x f base ω := by
  cases q : liveAfter S x ω
  · simp [potential,indicator,q]
    grind
  · have z := jump_zero_if_live S f base q
    simp [potential,indicator,q,z,Rat.add_zero]
    grind

theorem expectation_sub {α : Type} [DecidableEq α] (p : α→Rat) (L : List α)
    (f g : (α→Bool)→Rat) :
    expectation p L (fun ω => f ω-g ω)=expectation p L f-expectation p L g := by
  have e : (fun ω => f ω-g ω)=(fun ω => f ω+(-1)*g ω) := funext (fun ω => by grind)
  rw [e,exp_add,exp_scale]
  grind

/-- Exact conditional drift identity for one observable. It isolates the
survival coefficient, the uncovered value and each accepted edge's term
before any uniform asymptotic error allowance is substituted. -/
theorem potential_mean (S : State G) (x : Fin v) (f : Fin m→Rat) (base ref : Rat)
    (mark : Fin m→Rat) (s : Rat) (active : S.active x=true) (s0 : 0<s)
    (cap : s≤noMark S mark x) :
    expectation (roundLaw S mark s) (addresses v m) (potential S x f base ref) =
      ref+(base-ref)*(1-s) +
      ((List.finRange m).map fun e => if x∈G.support e then (f e-base)*
        expectation (roundLaw S mark s) (addresses v m)
          (fun ω => indicator (isolated S (fun f => ω (.inl f)) e)) else 0).sum := by
  let p := roundLaw S mark s
  let L := addresses v m
  have h : expectation p L (fun ω => indicator (liveAfter S x ω))=s :=
    survivor_exact S mark s x active s0 cap
  have e : potential S x f base ref = fun ω => ref+(base-ref)*
      (1-indicator (liveAfter S x ω))+jumpSum S x f base ω := funext (potential_decompose S x f base ref)
  rw [e,exp_add,exp_add,exp_const,exp_scale,expectation_sub,exp_const]
  change ref+(base-ref)*(1-expectation p L (fun ω => indicator (liveAfter S x ω))) +
    expectation p L (jumpSum S x f base) = _
  rw [h]
  unfold jumpSum
  rw [expectation_sum]
  apply congrArg (fun z => ref+(base-ref)*(1-s)+z)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases ha : x∈G.support a
  · simp [ha,exp_scale,p,L]
  · simp [ha,exp_const]

end BHPT.Nibble
