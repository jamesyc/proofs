module
public import BHPT.NibbleEditWidth
public import BHPT.NibbleExposure
public import BHPT.NibbleLinearDrift

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem mark_touch_mass (S : State G) (U : List (Fin v)) (mark : Fin m→Rat)
    (nn : ∀ e,0≤mark e) (inactive : ∀ e,(G.support e).all S.active=false → mark e=0)
    (R : Rat) (rows : ∀ x,((markedPositions S [x]).map mark).sum≤R) :
    ((List.finRange m).map fun e => if touchesTest G U e then mark e else 0).sum ≤
      (U.length:Rat)*R := by
  let q (e : Fin m) (x : Fin v) := if x∈G.support e then mark e else 0
  have q0 e x : 0≤q e x := by unfold q; split <;> first | exact nn e | exact Rat.le_refl
  have h e (_ : e∈List.finRange m) : (if touchesTest G U e then mark e else 0)≤(U.map (q e)).sum := by
    by_cases e' : touchesTest G U e=true
    · obtain ⟨x,hx,hu⟩ := List.any_eq_true.mp e'
      have paid := one_mem_le_sum U (q e) (fun x _ => q0 e x) (of_decide_eq_true hu)
      rw [ite_eq_left e']
      unfold q at paid
      rwa [ite_eq_left hx] at paid
    · rw [ite_eq_right e']
      exact sum_nonneg U _ (fun x _ => q0 e x)
  have all := rat_sum_map_le (List.finRange m) _ _ h
  rw [rat_sum_map_swap] at all
  have each x (_ : x∈U) : ((List.finRange m).map fun e => q e x).sum≤R := by
    unfold q
    rw [incident_equals_tracked S x mark inactive]
    exact rows x
  have up := rat_sum_map_le U _ _ each
  rw [rat_sum_const] at up
  exact Rat.le_trans all up

def seen (G : Hypergraph v m) (U : List (Fin v)) : Address v m→Bool
  | .inl e => touchesTest G U e
  | .inr x => decide (x∈U)

def firstLayer (G : Hypergraph v m) (U : List (Fin v)) : List (Address v m) :=
  (addresses v m).filter (seen G U)

def secondLayer (G : Hypergraph v m) (U : List (Fin v)) : List (Address v m) :=
  (addresses v m).filter fun a => !seen G U a

def stillRelevant (S : State G) (U : List (Fin v)) (ω : Address v m→Bool) : Address v m→Bool
  | .inl e => lateRelevant S U (fun f => ω (.inl f)) e
  | .inr _ => false

theorem first_layer_mass (S : State G) (U : List (Fin v)) (nd : U.Nodup) (p : Address v m→Rat)
    (law : ∀ a,0≤p a ∧ p a≤1)
    (R : Rat) (rows : ∀ x,((markedPositions S [x]).map fun e => p (.inl e)).sum≤R)
    (zero : ∀ e,(G.support e).all S.active=false → p (.inl e)=0) :
    ((firstLayer G U).map p).sum≤(U.length:Rat)*(R+1) := by
  unfold firstLayer addresses
  rw [List.filter_append,List.map_append,List.sum_append]
  simp only [List.filter_map,List.map_map,Function.comp_def]
  change (((List.finRange m).filter (touchesTest G U)).map (fun e => p (.inl e))).sum+
    (((List.finRange v).filter fun x => decide (x∈U)).map (fun x => p (.inr x))).sum≤_
  have left := mark_touch_mass S U (fun e => p (.inl e)) (fun e => (law _).1) zero R rows
  rw [←sum_filter_as_ite] at left
  have right := rat_sum_map_le ((List.finRange v).filter fun x => decide (x∈U))
    (fun x => p (.inr x)) (fun _ => 1) (fun x _ => (law _).2)
  rw [rat_sum_perm (finRange_filter_mem_perm U nd) (fun _ => (1:Rat)),rat_sum_const,Rat.mul_one] at right
  grind

theorem late_mark_mass (S : State G) (U : List (Fin v)) (H : Fin m→Bool) (mark : Fin m→Rat)
    (nn : ∀ e,0≤mark e) (inactive : ∀ e,(G.support e).all S.active=false → mark e=0)
    (B : Nat) (rank : ∀ e,(G.support e).length≤B) (R : Rat) (r0 : 0≤R)
    (rows : ∀ x,((markedPositions S [x]).map mark).sum≤R) :
    ((List.finRange m).map fun e => if lateRelevant S U H e then mark e else 0).sum≤
       (U.length:Rat)*(B:Rat)*R := by
  let Y := (provisional S U H).flatMap G.support
  have q e (_ : e∈List.finRange m) :
      (if lateRelevant S U H e then mark e else 0)≤(if touchesTest G Y e then mark e else 0) := by
    by_cases h : lateRelevant S U H e=true
    · obtain ⟨f,hf,hcl⟩ := List.any_eq_true.mp h
      obtain ⟨x,hx,hx'⟩ := (clash_iff G).mp hcl
      have z : touchesTest G Y e=true := List.any_eq_true.mpr
        ⟨x,hx',decide_eq_true (List.mem_flatMap.mpr ⟨f,hf,hx⟩)⟩
      simp [h,z]
    · rw [ite_eq_right h]
      split <;> first | exact nn e | exact Rat.le_refl
  have m := Rat.le_trans (rat_sum_map_le (List.finRange m) _ _ q) (mark_touch_mass S Y mark nn inactive R rows)
  have y : Y.length≤U.length*B := Nat.le_trans
    (flatMap_length_bound (provisional S U H) G.support B (fun e _ => rank e))
    (Nat.mul_le_mul_right B (provisional_count S U H))
  have cap := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr y) r0
  rw [Rat.natCast_mul] at cap
  exact Rat.le_trans m cap

theorem late_layer_mass (S : State G) (U : List (Fin v)) (ω : Address v m→Bool)
    (p : Address v m→Rat) (law : ∀ a,0≤p a)
    (B : Nat) (rank : ∀ e,(G.support e).length≤B) (R : Rat) (r0 : 0≤R)
    (rows : ∀ x,((markedPositions S [x]).map fun e => p (.inl e)).sum≤R)
    (zero : ∀ e,(G.support e).all S.active=false → p (.inl e)=0) :
    ((secondLayer G U).map fun a => if stillRelevant S U ω a then p a else 0).sum≤
      (U.length:Rat)*(B:Rat)*R := by
  unfold secondLayer addresses
  rw [List.filter_append,List.map_append,List.sum_append]
  simp only [List.filter_map,List.map_map,Function.comp_def]
  change (((List.finRange m).filter fun e => !touchesTest G U e).map
      (fun e => if lateRelevant S U (fun f => ω (.inl f)) e then p (.inl e) else 0)).sum +
    (((List.finRange v).filter fun x => !decide (x∈U)).map fun _ => (0:Rat)).sum≤_
  rw [rat_sum_const,Rat.mul_zero,Rat.add_zero,sum_filter_as_ite]
  apply Rat.le_trans _ (late_mark_mass S U (fun f => ω (.inl f)) (fun e => p (.inl e))
    (fun e => law _) zero B rank R r0 rows)
  apply rat_sum_map_le
  intro e _
  by_cases h : lateRelevant S U (fun f => ω (.inl f)) e=true
  · simp only [ite_eq_left h]
    split <;> first | exact Rat.le_refl | exact law _
  · simp [h]

end BHPT.Nibble
