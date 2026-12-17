module
public import BHPT.SmallCoreExceptionalHeavyCounts

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

/-- Exact integral replacement for m^(1/100); no real-power axioms,
rounding shortcuts or exponent-dependent hidden constants. -/
theorem hundredth_bracket (m : Nat) : ∃ r,r^100≤m ∧ m<(r+1)^100 := by
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨r,lo,hi⟩ := ih
    by_cases h : m+1<(r+1)^100
    · exact ⟨r,by omega,h⟩
    · have a : m+1=(r+1)^100 := by omega
      refine ⟨r+1,by omega,?_⟩
      rw [a]
      exact Nat.pow_lt_pow_left (show r+1<r+1+1 by omega) (by decide)

def largeSite (m weight : Nat) : Bool := decide (m^99<weight^100)

theorem heavy_integral_floor {m r u : Nat} (hi : m<(r+1)^100) (heavy : largeSite m u=true) :
    m<u*(r+1) := by
  have h : m^99<u^100 := of_decide_eq_true heavy
  have a := Nat.mul_lt_mul_of_lt_of_le hi (Nat.le_of_lt h) (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  have z : m*m^99=m^100 := by rw [Nat.mul_comm]; exact (Nat.pow_succ _ 99).symm
  have b : m^100<(u*(r+1))^100 := by
    rw [Nat.mul_pow,←z,Nat.mul_comm (u^100) ((r+1)^100)]
    exact a
  exact (Nat.pow_lt_pow_iff_left (by decide : 100≠0)).mp b

theorem light_integral_ceiling {m r u : Nat} (lo : r^100≤m) (light : largeSite m u=false) :
    u*r≤m := by
  have w : u^100≤m^99 := Nat.le_of_not_gt (of_decide_eq_false light)
  apply (Nat.pow_le_pow_iff_left (by decide : 100≠0)).mp
  rw [Nat.mul_pow,Nat.pow_succ m 99]
  exact Nat.mul_le_mul w lo

/-- From truly occupied heavy sites and their exact original weight
invoice, obtain the row and column counts needed by the heavy-pair
exclusion bounds. The same estimate is used at a guest or host. -/
theorem original_heavy_count {α : Type} (L : List α) (load : α→Nat)
    {m r B : Nat} (pos : 0<m) (hi : m<(r+1)^100)
    (heavy : ∀ x∈L,largeSite m (load x)=true) (cap : mass L load≤B*m) :
    L.length≤B*(r+1) := by
  have z := DegreeLedger.sum_map_le L (fun _ => m) (fun x => load x*(r+1))
    (fun x h => Nat.le_of_lt (heavy_integral_floor hi (heavy x h)))
  change mass L _≤mass L _ at z
  have eq : (fun x => load x*(r+1))=(fun x => (r+1)*load x) :=
    funext fun _ => Nat.mul_comm _ _
  rw [mass_const,eq,mass_scale] at z
  have z := Nat.le_trans z (Nat.mul_le_mul_left _ cap)
  have move : (r+1)*(B*m)=(B*(r+1))*m := by ac_rfl
  rw [move,Nat.mul_comm m L.length] at z
  exact Nat.le_of_mul_le_mul_right z pos

/-- With a symbolic but completely explicit order threshold, both
native heavy-pair per-insertion loss and the fixed-address total
lost weight are bounded. Repetitions in the pair book only loosen
the count, so this also covers repeated old auxiliary-only pairs. -/
theorem heavy_cubic_budget {m r B : Nat} (lo : r^100≤m)
    (large : 10000*(B+1)≤r) :
    let K := B*(r+1)
    10000*(K*(K*K))≤m ∧ 10000*((K+(K*K)*K)*B)≤m := by
  let K := B*(r+1)
  have rr : 2≤r := by omega
  have rp : 0<r := by omega
  have br : B≤r := by omega
  have r₂ : r+1≤r^2 := by
    have t := Nat.mul_le_mul_right r rr
    rw [Nat.pow_succ,Nat.pow_one]
    omega
  have k : K≤r^3 := by
    change B*(r+1)≤r^3
    rw [show r^3=r*r^2 by rw [Nat.pow_succ,Nat.mul_comm]]
    exact Nat.mul_le_mul br r₂
  have cube : K*(K*K)≤r^9 := by
    have a := Nat.mul_le_mul k (Nat.mul_le_mul k k)
    rw [←Nat.pow_add,←Nat.pow_add] at a
    exact a
  have k' : K≤r^9 := Nat.le_trans k (Nat.pow_le_pow_right rp (by decide))
  have add : K+(K*K)*K≤2*r^9 := by
    have e := Nat.add_le_add k' cube
    rw [Nat.mul_assoc K K K]
    omega
  have first : 10000*(K*(K*K))≤r^10 := by
    have z := Nat.mul_le_mul (show 10000≤r by omega) cube
    rw [show r*r^9=r^10 from (Nat.mul_comm _ _).trans (Nat.pow_succ r 9).symm] at z
    exact z
  have second : 10000*((K+(K*K)*K)*B)≤r^12 := by
    have q := Nat.mul_le_mul (show 2≤r from rr) (Nat.le_refl (r^9))
    rw [show r*r^9=r^10 from (Nat.mul_comm _ _).trans (Nat.pow_succ r 9).symm] at q
    have q := Nat.mul_le_mul (Nat.le_trans add q) br
    rw [show r^10*r=r^11 from (Nat.pow_succ r 10).symm] at q
    have q := Nat.mul_le_mul (show 10000≤r by omega) q
    rw [show r*r^11=r^12 from (Nat.mul_comm _ _).trans (Nat.pow_succ r 11).symm] at q
    exact q
  exact ⟨Nat.le_trans first (Nat.le_trans (Nat.pow_le_pow_right rp (by decide)) lo),
    Nat.le_trans second (Nat.le_trans (Nat.pow_le_pow_right rp (by decide)) lo)⟩

end BHPT.SmallCore.ExceptionalSelected
