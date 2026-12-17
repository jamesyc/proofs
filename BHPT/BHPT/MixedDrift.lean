module
public import BHPT.ProductDrift

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def observations (S : State G) (X : List (Fin v)) (ref base : Fin v→Rat)
    (f : Fin v→Fin m→Rat) (ω : Address v m→Bool) : List Delta :=
  X.map fun x => {
    before := ref x
    after := potential S x (f x) (base x) (ref x) ω
    disturbed := !liveAfter S x ω
    fixed := fun h => by
      have h' : liveAfter S x ω=true := by cases q : liveAfter S x ω <;> simp_all
      simp [potential,h']
  }

def predicted (S : State G) (p : Address v m→Rat) (X : List (Fin v)) (ref base : Fin v→Rat)
    (f : Fin v→Fin m→Rat) : List Delta :=
  X.map fun x => {
    before := ref x
    after := expectation p (addresses v m) (potential S x (f x) (base x) (ref x))
    disturbed := true
    fixed := fun h => by cases h
  }

def removedPairs (S : State G) (X : List (Fin v)) (ω : Address v m→Bool) : Rat :=
  (X.map fun a => (X.map fun b =>
    if a=b then 0 else indicator (!liveAfter S a ω && !liveAfter S b ω)).sum).sum

theorem removedPairs_nonneg (S : State G) (X : List (Fin v)) (ω : Address v m→Bool) :
    0≤removedPairs S X ω := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split
  · exact Rat.le_refl
  · unfold indicator
    split
    · decide
    · exact Rat.le_refl

theorem removedPairs_one (S : State G) (X : List (Fin v)) (nd : X.Nodup)
    (ω : Address v m→Bool) (h : 2≤count X (fun x => !liveAfter S x ω)) :
    1≤removedPairs S X ω := by
  let w a b := if a=b then (0:Rat) else indicator (!liveAfter S a ω && !liveAfter S b ω)
  have nn a b : 0≤w a b := by
    dsimp [w]
    split
    · exact Rat.le_refl
    · unfold indicator
      split
      · decide
      · exact Rat.le_refl
  obtain ⟨a,ha,b,hb,ne,fa,fb⟩ := two_incident X nd _ h
  have hit := one_mem_le_sum X (w a) (fun b _ => nn a b) hb
  have large := one_mem_le_sum X (fun a => (X.map (w a)).sum)
    (fun a _ => sum_nonneg X (w a) (fun b _ => nn a b)) ha
  have exactly : w a b=1 := by
    change (if a=b then 0 else indicator (!liveAfter S a ω && !liveAfter S b ω))=1
    rw [ite_eq_right ne,Bool.and_eq_true_iff.mpr ⟨fa,fb⟩]
    rfl
  rw [exactly] at hit
  exact Rat.le_trans hit large

theorem mean_first_order (S : State G) (p : Address v m→Rat) (X : List (Fin v))
    (ref base : Fin v→Rat) (f : Fin v→Fin m→Rat) :
    expectation p (addresses v m) (fun ω => firstOrder (observations S X ref base f ω)) =
      firstOrder (predicted S p X ref base f) := by
  induction X with
  | nil => exact exp_const p _ 0
  | cons x X ih =>
    let R := (X.map ref).prod
    have first (ω : Address v m→Bool) : productBefore (observations S X ref base f ω) = R := by
      simp [productBefore,observations,List.map_map,Function.comp_def,R]
    have first' : productBefore (predicted S p X ref base f) = R := by
      simp [productBefore,predicted,List.map_map,Function.comp_def,R]
    calc
      _ = expectation p (addresses v m) (fun ω =>
           R*(potential S x (f x) (base x) (ref x) ω-ref x) +
            ref x*firstOrder (observations S X ref base f ω)) := by
        apply congrArg (expectation p (addresses v m))
        funext ω
        change (_-ref x)*productBefore (observations S X ref base f ω)+_ = _
        rw [first,Rat.mul_comm (_-ref x) R]
        rfl
      _ = _ := by
        rw [exp_add,exp_scale,expectation_sub,exp_const,exp_scale,ih]
        change _ = (expectation p _ _-ref x)*productBefore (predicted S p X ref base f)+_
        rw [first',Rat.mul_comm R]
        rfl

theorem pair_probability_sum (S : State G) (X : List (Fin v))
    (p : Address v m→Rat) (bound : Rat) (b0 : 0≤bound)
    (pairs : ∀ x∈X,∀ y∈X,x≠y →
      expectation p (addresses v m) (fun ω => indicator (!liveAfter S x ω && !liveAfter S y ω))≤bound) :
    expectation p (addresses v m) (removedPairs S X)≤(X.length:Rat)*(X.length:Rat)*bound := by
  unfold removedPairs
  rw [expectation_sum]
  have h1 x (hx : x∈X) :
      expectation p (addresses v m) (fun ω => (X.map fun y =>
        if x=y then 0 else indicator (!liveAfter S x ω && !liveAfter S y ω)).sum)≤(X.length:Rat)*bound := by
    rw [expectation_sum]
    have h := rat_sum_map_le X (fun y => expectation p (addresses v m) (fun ω =>
        if x=y then 0 else indicator (!liveAfter S x ω && !liveAfter S y ω))) (fun _ => bound) (fun y hy => by
      by_cases eq : x=y
      · simp only [ite_eq_left eq,exp_const]
        exact b0
      · simp only [ite_eq_right eq]
        exact pairs x hx y hy eq)
    rwa [rat_sum_const] at h
  have all := rat_sum_map_le X _ (fun _ => (X.length:Rat)*bound) h1
  rw [rat_sum_const] at all
  grind

/-- The multi-vertex local potential's expected first-order error is
charged to the sum of genuine simultaneous removals. This conclusion uses no
independence of the test products or of separate vertices' outcomes. -/
theorem expected_mixed_remainder (S : State G) (X : List (Fin v)) (nd : X.Nodup)
    (p : Address v m→Rat) (law : ∀ a∈addresses v m, 0≤p a ∧ p a≤1)
    (ref base : Fin v→Rat) (f : Fin v→Fin m→Rat) (C B : Rat) (c0 : 0≤C) (b0 : 0≤B)
    (box : ∀ x∈X, ∀ ω, Box (ref x) C ∧ Box (potential S x (f x) (base x) (ref x) ω) C)
    (pairs : ∀ x∈X,∀ y∈X,x≠y →
      expectation p (addresses v m) (fun ω => indicator (!liveAfter S x ω && !liveAfter S y ω))≤B) :
    Box (expectation p (addresses v m) (fun ω => remainder (observations S X ref base f ω)))
      (2*((X.length:Rat)+1)*C^X.length*(X.length:Rat)*(X.length:Rat)*B) := by
  let H := 2*((X.length:Rat)+1)*C^X.length
  let Q := (X.length:Rat)*(X.length:Rat)*B
  have n0 : 0≤(X.length:Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have h0 : 0≤H := Rat.mul_nonneg (Rat.mul_nonneg (by decide) n0) (Rat.pow_nonneg c0)
  have point ω : Box (remainder (observations S X ref base f ω)) (H*removedPairs S X ω) := by
    have frame (z : Delta) (hz : z∈observations S X ref base f ω) :
        Box z.before C ∧ Box z.after C := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact box x hx ω
    have exact' := product_remainder_box (observations S X ref base f ω) C frame
    have size : (observations S X ref base f ω).length=X.length := List.length_map ..
    have cnt : count (observations S X ref base f ω) Delta.disturbed =
        count X (fun x => !liveAfter S x ω) := by
      simp [observations,count,List.filter_map,Function.comp_def]
    rw [size,cnt] at exact'
    change Box _ (if 2≤count X (fun x => !liveAfter S x ω) then H else 0) at exact'
    have larger : (if 2≤count X (fun x => !liveAfter S x ω) then H else 0)≤H*removedPairs S X ω := by
      split
      · have one := removedPairs_one S X nd ω ‹_›
        simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left one h0
      · exact Rat.mul_nonneg h0 (removedPairs_nonneg S X ω)
    exact ⟨by have h := exact'.1; grind,Rat.le_trans exact'.2 larger⟩
  have up := exp_mono p _ law _ _ (fun ω => (point ω).2)
  have dn := exp_mono p _ law _ _ (fun ω => (point ω).1)
  rw [exp_scale] at up
  have eq : (fun ω => -(H*removedPairs S X ω))=(fun ω => (-H)*removedPairs S X ω) := by
    funext ω
    grind
  rw [eq,exp_scale] at dn
  have pBound := pair_probability_sum S X p B b0 pairs
  have pp := Rat.mul_le_mul_of_nonneg_left pBound h0
  have e : 2*((X.length:Rat)+1)*C^X.length*(X.length:Rat)*(X.length:Rat)*B=H*Q := by
    dsimp [H,Q]; grind
  rw [e]
  exact ⟨by grind,Rat.le_trans up pp⟩

end BHPT.Nibble
