module
public import BHPT.SmallCoreBlockSampleExact
public import BHPT.SmallCoreGiantLeaves

@[expose] public section

/-! Physical VL exclusion pressure from original depth and exact
degree. The other large factors are fixed reciprocals, not asymptotic
estimates. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs

namespace State
variable {F : Family b} (S : State F)

theorem used_neighbors_degree_bound (x : Fin b) :
    (S.usedNeighbors x).length≤S.used.degree x := by
  have nd : (S.usedNeighbors x).Nodup := forestNeighbors_nodup (List.nodup_finRange _)
  have sub : S.usedNeighbors x⊆(spokes S.used x).map (other x) := by
    intro y ym
    obtain ⟨e,em,edge⟩ := (S.used_neighbors_iff x y).mp ym
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact List.mem_map.mpr ⟨e,(mem_spokes _ _ _).mpr ⟨em,.inl rfl⟩,by simp [other]⟩
    · exact List.mem_map.mpr ⟨e,(mem_spokes _ _ _).mpr ⟨em,.inr rfl⟩,by simp [other,e.low_ne_high.symm]⟩
  have h := nd.length_le_of_subset sub
  rw [List.length_map] at h
  exact h

theorem predecessor_cap_from_root_order (i : Fin b) (root u : Fin (F i).order)
    (fixed earlier : List (Fin (F i).order)) (history : (S.live i).Perm (fixed++earlier))
    (ordering : ∀ v∈earlier,(F i).graph.depth root v≤(F i).graph.depth root u) :
    (S.predecessorNames i u).length≤fixed.length+1 := by
  classical
  let q := fun y : Fin (F i).order => decide ((F i).graph.Adj u y)
  have across : ((S.live i).filter q).length=((fixed++earlier).filter q).length :=
    (history.filter q).length_eq
  have nd := history.nodup (S.distinct i)
  have ed : (earlier.filter q).Nodup := (List.nodup_append.mp nd).2.1.filter _
  have tail : (earlier.filter q).length≤1 := by
    by_cases h : earlier.filter q=[]
    · simp [h]
    · obtain ⟨v,vm⟩ := List.exists_mem_of_ne_nil _ h
      have sub : earlier.filter q⊆[v] := by
        intro z zm
        have v' := List.mem_filter.mp vm
        have z' := List.mem_filter.mp zm
        exact List.mem_singleton.mpr (earlier_neighbor_unique (F i) root
          (of_decide_eq_true z'.2) (of_decide_eq_true v'.2) (ordering z z'.1) (ordering v v'.1))
      exact ed.length_le_of_subset sub
  unfold predecessorNames
  rw [List.length_map]
  change ((S.live i).filter q).length≤_
  rw [across,List.filter_append,List.length_append]
  exact Nat.add_le_add (List.length_filter_le _ _) tail

end State

namespace PaperPressure

def K (R : Nat) : Nat := R^10
def side (R T : Nat) : Nat := T+(K R*T)+16000*T+(2001+2*R^2)*(K R*T)
def dual (R T : Nat) : Nat := 2*(16001*(K R*T)+T)+(K R*T)*K R

theorem side_growth (R T : Nat) (large : 1000000≤R) : side R T≤R^21*T := by
  have r1 : 1≤R := by omega
  have r3 : 3≤R := by omega
  have rSq : 2001≤R^2 :=
    Nat.le_trans (by decide : 2001≤1000000^2) (Nat.pow_le_pow_left large 2)
  have s := Nat.mul_le_mul_right (R^2) r3
  have cubic : 2001+2*R^2≤R^3 := by
    rw [show R^3=R^2*R from Nat.pow_succ _ _]
    rw [Nat.mul_comm (R^2)]
    omega
  have bound := Nat.mul_le_mul_right (K R*T) cubic
  have rearr : R^3*(K R*T)=R^13*T := by
    unfold K
    rw [←Nat.mul_assoc,←Nat.pow_add]
  rw [rearr] at bound
  have Rk : R≤K R := by
    simpa only [K,Nat.pow_one] using (Nat.pow_le_pow_right r1 (show 1≤10 by decide))
  have c : 16001≤K R := by omega
  have top : 2*K R≤R^13 := by
    have e := Nat.mul_le_mul_right (K R) (show 2≤R by omega)
    have h : R*(K R)=R^11 := by unfold K; rw [Nat.mul_comm R,←Nat.pow_succ]
    rw [h] at e
    exact Nat.le_trans e (Nat.pow_le_pow_right r1 (by decide : 11≤13))
  have low : T+K R*T+16000*T≤R^13*T := by
    have fee : 16001+K R≤R^13 := by omega
    have m := Nat.mul_le_mul_right T fee
    rw [Nat.add_mul,show (16001:Nat)=1+16000 by decide,Nat.add_mul,Nat.one_mul] at m
    omega
  have next := Nat.mul_le_mul_right (R^13*T) (show 2≤R by omega)
  have fix : R*(R^13*T)=R^14*T := by
    rw [←Nat.mul_assoc,Nat.mul_comm R,←Nat.pow_succ]
  rw [fix] at next
  have eq : 2*(R^13*T)=R^13*T+R^13*T := by omega
  rw [eq] at next
  have v : side R T≤R^14*T := by
    unfold side
    omega
  exact Nat.le_trans v (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right r1 (by decide : 14≤21)))

theorem dual_growth (R T : Nat) (large : 1000000≤R) : dual R T≤R^21*T := by
  let D := K R*T
  have r1 : 1≤R := by omega
  have K1 : 1≤K R := Nat.pow_pos (by omega)
  have tD : T≤D := by
    have := Nat.mul_le_mul_right T K1
    simpa only [D,Nat.one_mul] using this
  have kR : R≤K R := by
    simpa only [K,Nat.pow_one] using (Nat.pow_le_pow_right r1 (show 1≤10 by decide))
  have before : 2*(16001*D+T)≤K R*D := by
    have a := Nat.mul_le_mul_right D (show 32004≤K R by omega)
    have e : 32004*D=2*(16001*D+D) := by omega
    rw [e] at a
    omega
  have c : K R*D+D*K R≤R^21*T := by
    have step := Nat.mul_le_mul_right (K R*D) (show 2≤R by omega)
    have l : (2:Nat)*(K R*D)=K R*D+D*K R := by rw [Nat.mul_comm D]; omega
    have r : R*(K R*D)=R^21*T := by
      unfold D K
      rw [←Nat.mul_assoc (R^10),←Nat.pow_add]
      rw [←Nat.mul_assoc,Nat.mul_comm R,←Nat.pow_succ]
    rw [l,r] at step
    exact step
  exact Nat.le_trans (Nat.add_le_add_right before (D*K R)) c

/-- A single explicit scale dominates the row and dual weighted budgets.
No proportionality constant depends on the chosen block. -/
theorem budget_scale (R T q u : Nat) (large : 1000000≤R)
    (micro : 1000*R^100*T≤q) (upper : u≤R^21*T) :
    u≤q/(1000*R^40) := by
  have r0 : 0<R := by omega
  have pos := Nat.mul_pos (by decide : 0<1000) (Nat.pow_pos (n:=40) r0)
  apply (Nat.le_div_iff_mul_le pos).mpr
  apply Nat.le_trans (Nat.mul_le_mul_right _ upper)
  have eq : (R^21*T)*(1000*R^40)=1000*R^61*T := by
    calc
      _=(1000*(R^21*R^40))*T := by ac_rfl
      _=_ := by rw [←Nat.pow_add]
  rw [eq]
  apply Nat.le_trans _ micro
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 61≤100)))

theorem side_scale (R T q : Nat) (large : 1000000≤R) (micro : 1000*R^100*T≤q) :
    side R T≤q/(1000*R^40) :=
  budget_scale R T q _ large micro (side_growth R T large)

theorem dual_scale (R T q : Nat) (large : 1000000≤R) (micro : 1000*R^100*T≤q) :
    dual R T≤q/(1000*R^40) :=
  budget_scale R T q _ large micro (dual_growth R T large)

theorem weighted_dual_scale (R T q : Nat) (large : 1000000≤R) (micro : 1000*R^100*T≤q)
    (t : Rat) (t0 : 0≤t) :
    (dual R T:Rat)*t≤(q:Rat)*t/(1000*(R:Rat)^40) := by
  let a := 1000*R^40
  have a0 : 0<a := Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0<R))
  have m := (Nat.le_div_iff_mul_le a0).mp (dual_scale R T q large micro)
  have p := Rat.natCast_le_natCast.mpr m
  push_cast at p
  have d0 : (0:Rat)<1000*(R:Rat)^40 :=
    Rat.mul_pos (by decide) (Rat.pow_pos (Rat.natCast_pos.mpr (by omega : 0<R)))
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d0)]
  have z := Rat.mul_le_mul_of_nonneg_right p t0
  grind

end PaperPressure
end BHPT.SmallCore.BlockEligibility
