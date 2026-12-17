module
public import BHPT.PathCaseMultiplicityNumeric
public import BHPT.PathCDEFiniteRooms

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble PinMerge WeightedSplit

/-- The real Stage B all-ticket cap, even when C uses the even side order
and the master census uses the next odd order. -/
theorem fourth_spread_bound {v N r : Nat} (_v0 : 0<v) (NV : N≤2*v)
    (cap : r≤fourthUp N+11) : r≤15*sampleScale v := by
  have rt := Nat.sqrt_le N.sqrt
  have rr : (N.sqrt.sqrt)^4≤N := by
    rw [show (N.sqrt.sqrt)^4=(N.sqrt.sqrt*N.sqrt.sqrt)*(N.sqrt.sqrt*N.sqrt.sqrt) by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul rt rt) (Nat.sqrt_le N)
  have up : N<(4*sampleScale v)^4 := by
    have t := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=v)) (show 0<2 by decide)
    rw [←Nat.pow_succ'] at t
    refine Nat.lt_of_le_of_lt NV (Nat.lt_of_lt_of_le t ?_)
    unfold sampleScale
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_add,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    omega
  have r0 : N.sqrt.sqrt<4*sampleScale v := by
    apply Classical.byContradiction
    intro neg
    have h : 4*sampleScale v≤N.sqrt.sqrt := by omega
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left h 4) rr)) up
  have S := sample_scale_pos v
  unfold fourthUp at cap
  omega

def fourthSpreadCut (A p : Nat) : Nat :=
  2^(4*powDominanceCutoff (A*4^p) p)

theorem fourth_spread_clock {v A p : Nat} (big : fourthSpreadCut A p≤v) :
    A*(v.log2+1)^p≤sampleScale v := by
  have v0 : 0<v := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big
  have i := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr big
  change 4*powDominanceCutoff (A*4^p) p≤v.log2 at i
  let t := v.log2/4
  have k : powDominanceCutoff (A*4^p) p≤t := by unfold t;omega
  have a : v.log2+1≤4*(t+1) := by unfold t;omega
  have z := Nat.mul_le_mul_left A (Nat.pow_le_pow_left a p)
  rw [Nat.mul_pow,←Nat.mul_assoc] at z
  exact Nat.le_trans z (two_pow_dominates_from_cutoff (A*4^p) p t k)

theorem fourth_spread_room {v N r : Nat} (v16 : 16≤v)
    (big : fourthSpreadCut 16 3≤v) (NV : N≤2*v) (cap : r≤fourthUp N+11) :
    (r+1)*sampleScale v≤v ∧ r*v.log2^3≤v := by
  let S := sampleScale v
  have s := fourth_spread_bound (show 0<v by omega) NV cap
  change r≤15*S at s
  have S0 : 0<S := sample_scale_pos v
  have e := fourth_spread_clock big
  change 16*(v.log2+1)^3≤S at e
  have s16 : 16≤S := by
    have z := Nat.mul_le_mul_left 16 (show 1≤(v.log2+1)^3 from Nat.pow_pos (by omega))
    rw [Nat.mul_one] at z
    exact Nat.le_trans z e
  have a : r+1≤16*S := by omega
  have a' : 16*S≤S^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right S s16
  have rr := Nat.mul_le_mul s (Nat.pow_le_pow_left (show v.log2≤v.log2+1 by omega) 3)
  have hh : 15*(v.log2+1)^3≤S := Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) e
  rw [Nat.mul_right_comm] at rr
  have last := Nat.le_trans (Nat.mul_le_mul_right S hh)
    (show S*S≤v from by
      rw [←Nat.pow_two]
      exact Nat.le_trans (Nat.pow_le_pow_right S0 (by decide : 2≤4)) (sample_scale_fourth _ (by omega)))
  have rent := Nat.mul_le_mul_right S (Nat.le_trans a a')
  rw [←Nat.pow_succ] at rent
  have pow := Nat.le_trans (Nat.pow_le_pow_right S0 (by decide : 3≤4))
    (sample_scale_fourth v (by omega))
  exact ⟨Nat.le_trans rent pow,Nat.le_trans rr last⟩

theorem e_room_with_spread {P τ Δ : Rat} {C j v m t r : Nat}
    (vlarge : eRoomCutoff P τ Δ C j≤v) (τ0 : 0<τ) (τ1 : τ≤1) (Δ0 : 0<Δ) (P1 : 1≤P)
    (m2 : m≤2*v) (t2 : t≤v*v)
    (cap : (r+1)*sampleScale v≤v ∧ r*v.log2^3≤v) :
    Nonempty (SampleRoom v m t r P τ Δ) := by
  let ζ := pathRoomTick τ Δ
  have v16 : 16≤v := Nat.le_trans (Nat.le_max_left ..) vlarge
  have lim := Nat.le_trans (Nat.le_max_right ..) vlarge
  obtain ⟨pos,small,gap⟩ := path_room_tick τ0 Δ0
  have lim' := Nat.le_trans (Nat.le_max_right ..) lim
  exact ⟨⟨ζ,sampleScale v,24,τ0,τ1,P1,pos,small,gap,sample_scale_pos v,cap.1,
    sample_scale_from_cutoff _ _ (Nat.le_trans (Nat.le_max_left ..) lim'),
    path_room_rows v16 m2 t2,cap.2,Nat.le_trans (Nat.le_max_right ..) lim'⟩⟩

end BHPT.PathCase.StageG
