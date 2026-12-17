module
public import BHPT.PathDNominalScales

@[expose] public section

/-! A common finite cutoff for the two payment samplers. The
price and precision are fixed before the host order; an actual
polylogarithmic pair cap is enough for both rent and exposure. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble PinMerge WeightedSplit

def pathRoomTick (τ Δ : Rat) := min (τ/16) (Δ/770)

theorem path_room_tick {τ Δ : Rat} (t : 0<τ) (e : 0<Δ) :
    0<pathRoomTick τ Δ ∧ pathRoomTick τ Δ≤τ/8 ∧ 385*pathRoomTick τ Δ≤Δ := by
  have a : 0<τ/16 := Rat.mul_pos t (Rat.inv_pos.mpr (by decide))
  have b : 0<Δ/770 := Rat.mul_pos e (Rat.inv_pos.mpr (by decide))
  have u : pathRoomTick τ Δ≤τ/16 := by unfold pathRoomTick; rw [Rat.min_def]; split <;> grind only
  have v : pathRoomTick τ Δ≤Δ/770 := by unfold pathRoomTick; rw [Rat.min_def]; split <;> grind only
  have τc : τ/16≤τ/8 := by
    rw [Rat.div_def,Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_left (by decide +kernel) (Rat.le_of_lt t)
  have ec : 385*(Δ/770)≤Δ := by
    rw [Rat.div_def]
    have r := Rat.div_mul_cancel (a:=Δ) (by decide : (770:Rat)≠0)
    rw [Rat.div_def] at r
    grind only
  refine ⟨?_,Rat.le_trans u τc,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left v (by decide)) ec⟩
  unfold pathRoomTick
  rw [Rat.min_def]
  split <;> assumption

def pathRoomCapCut (C j : Nat) := 2^(4*PinMerge.powDominanceCutoff ((C+1)*4^(j+3)) (j+3))

theorem path_room_cap (C j : Nat) (v r : Nat) (bv : pathRoomCapCut C j≤v)
    (cap : r≤C*(v.log2+1)^j) : (r+1)*sampleScale v≤v ∧ r*v.log2^3≤v := by
  let t := v.log2/4
  have v0 : 0<v := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) bv
  have low : powDominanceCutoff ((C+1)*4^(j+3)) (j+3)≤t := by
    have h := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr bv
    change 4*powDominanceCutoff ((C+1)*4^(j+3)) (j+3)≤v.log2 at h
    omega
  have ps : v.log2+1≤4*(t+1) := by dsimp [t]; omega
  have upper := Nat.mul_le_mul_left (C+1) (Nat.pow_le_pow_left ps (j+3))
  have y := two_pow_dominates_from_cutoff ((C+1)*4^(j+3)) (j+3) t low
  rw [Nat.mul_pow,←Nat.mul_assoc] at upper
  have exp : (C+1)*(v.log2+1)^(j+3)≤sampleScale v := Nat.le_trans upper y
  have pp : 0<v.log2+1 := by omega
  have up : r+1≤sampleScale v := by
    have p0 : 1≤(v.log2+1)^j := Nat.pow_pos pp
    have w := Nat.mul_le_mul_right ((v.log2+1)^j) (show 1≤(v.log2+1)^3 from Nat.pow_pos pp)
    rw [Nat.one_mul,←Nat.pow_add, Nat.add_comm 3 j] at w
    have k := Nat.mul_le_mul_left (C+1) w
    have q := Nat.le_trans k exp
    rw [Nat.add_mul,Nat.one_mul] at q
    omega
  have rpow : r*v.log2^3≤sampleScale v := by
    have a := Nat.mul_le_mul cap (Nat.pow_le_pow_left (show v.log2≤v.log2+1 by omega) 3)
    rw [Nat.mul_assoc,←Nat.pow_add] at a
    exact Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_right _ (show C≤C+1 by omega)) exp)
  have s0 := sample_scale_pos v
  have s4 := sample_scale_fourth v v0
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right _ up) (Nat.le_trans
      (show sampleScale v*sampleScale v≤(sampleScale v)^4 from by
        rw [←Nat.pow_two]; exact Nat.pow_le_pow_right s0 (by decide)) s4)
  · exact Nat.le_trans rpow (Nat.le_trans
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right s0 (by decide : 1≤4)) s4)

theorem path_room_rows {v m t : Nat} (v16 : 16≤v) (m2 : m≤2*v) (t2 : t≤v*v) :
    2*t+AtomResourceCount t v m+m+v+v≤(sampleScale v)^24 := by
  have edge : (Edge.complete v).length≤v*v := by
    rw [Edge.length_complete]
    have h := Edge.twice_capacity v
    have p := Nat.mul_le_mul_left v (show v-1≤v by omega)
    omega
  have m2' := Nat.mul_le_mul_right v m2
  rw [Nat.mul_assoc] at m2'
  have all : 2*t+AtomResourceCount t v m+m+v+v≤v^3 := by
    have h := Nat.mul_le_mul_left (v*v) v16
    have j := Nat.mul_le_mul_right v (show 1≤v by omega)
    rw [Nat.one_mul] at j
    rw [Nat.pow_succ,Nat.pow_two]
    unfold AtomResourceCount
    omega
  exact sample_scale_test_count v _ 3 v16 all

def dRoomCutoff (P τ Δ : Rat) (C j : Nat) : Nat :=
  let ζ := pathRoomTick τ Δ
  max 16 (max (pathRoomCapCut C j)
    (max (sampleScaleCutoff (rawCutoff 24 ζ
      (exposure (splitAmplifier ζ*(528*P)) (splitAmplifier ζ*1) 7)))
      (bulkVacancyCutoff 3 8 18 (P*splitAmplifier ζ) (1-ζ) (P*splitAmplifier ζ) (1-ζ) ζ)))

def eRoomCutoff (P τ Δ : Rat) (C j : Nat) : Nat :=
  let ζ := pathRoomTick τ Δ
  max 16 (max (pathRoomCapCut C j)
    (max (sampleScaleCutoff (rawCutoff 24 ζ
      (exposure (splitAmplifier ζ*splitPairCost P) (splitAmplifier ζ*1) 13)))
      (bulkVacancyCutoff 6 8 17 (P*splitAmplifier ζ) (1-ζ) (P*splitAmplifier ζ) (1-ζ) ζ)))

theorem d_room_finite {P τ Δ : Rat} {C j v m t r : Nat}
    (vlarge : dRoomCutoff P τ Δ C j≤v) (τ0 : 0<τ) (τ1 : τ≤1) (Δ0 : 0<Δ) (P1 : 1≤P)
    (m2 : m≤2*v) (t2 : t≤v*v) (pairCap : r≤C*(v.log2+1)^j) :
    Nonempty (Arm.Room v m t r P τ Δ) := by
  let ζ := pathRoomTick τ Δ
  have v16 : 16≤v := Nat.le_trans (Nat.le_max_left ..) vlarge
  have lim := Nat.le_trans (Nat.le_max_right ..) vlarge
  have cap := path_room_cap C j v r (Nat.le_trans (Nat.le_max_left ..) lim) pairCap
  obtain ⟨pos,small,gap⟩ := path_room_tick τ0 Δ0
  have lim' := Nat.le_trans (Nat.le_max_right ..) lim
  exact ⟨⟨ζ,sampleScale v,24,τ0,τ1,P1,pos,small,gap,sample_scale_pos v,cap.1,
    sample_scale_from_cutoff _ _ (Nat.le_trans (Nat.le_max_left ..) lim'),
    path_room_rows v16 m2 t2,cap.2,Nat.le_trans (Nat.le_max_right ..) lim'⟩⟩

theorem e_room_finite {P τ Δ : Rat} {C j v m t r : Nat}
    (vlarge : eRoomCutoff P τ Δ C j≤v) (τ0 : 0<τ) (τ1 : τ≤1) (Δ0 : 0<Δ) (P1 : 1≤P)
    (m2 : m≤2*v) (t2 : t≤v*v) (pairCap : r≤C*(v.log2+1)^j) :
    Nonempty (SampleRoom v m t r P τ Δ) := by
  let ζ := pathRoomTick τ Δ
  have v16 : 16≤v := Nat.le_trans (Nat.le_max_left ..) vlarge
  have lim := Nat.le_trans (Nat.le_max_right ..) vlarge
  have cap := path_room_cap C j v r (Nat.le_trans (Nat.le_max_left ..) lim) pairCap
  obtain ⟨pos,small,gap⟩ := path_room_tick τ0 Δ0
  have lim' := Nat.le_trans (Nat.le_max_right ..) lim
  exact ⟨⟨ζ,sampleScale v,24,τ0,τ1,P1,pos,small,gap,sample_scale_pos v,cap.1,
    sample_scale_from_cutoff _ _ (Nat.le_trans (Nat.le_max_left ..) lim'),
    path_room_rows v16 m2 t2,cap.2,Nat.le_trans (Nat.le_max_right ..) lim'⟩⟩

end BHPT.PathCase.StageG
