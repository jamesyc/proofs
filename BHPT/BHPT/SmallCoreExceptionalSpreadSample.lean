module
public import BHPT.SmallCoreSampleExpansion
public import BHPT.SmallCoreExceptionalSpreadNativeTape

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open SampleFactorial SafePairs DiffuseOwner ForestRun

def onePool (floor : Nat) (pos : 0<floor) : PoolLayout d 1 :=
  ⟨fun _ => 0,fun _ => floor,fun _ => pos,fun _ _ => true⟩

theorem one_pool_layout (R : ForestRun d n) (L : List (SampleFactorial.Site d 1))
    (len : L.length=n) (floor : Nat) (positive : 0<floor) (size : R.enough floor) :
    actualLayout (onePool floor positive) R L := by
  induction R generalizing L with
  | finished => cases L <;> simp_all [actualLayout]
  | @draw n A a0 nd next ih =>
    cases L with
    | nil => simp at len
    | cons v L =>
      refine ⟨size.1,?_,fun x => ih x L (by simpa using len) (size.2 x)⟩
      intro x _
      have e : v.pool=0 := Fin.ext (by have h := v.pool.isLt; omega)
      simp [PoolLayout.allows,onePool,e]

private theorem forecast_OnePool (I Y : List (Fin d)) (L : List (SampleFactorial.Site d 1))
    (floor : Nat) (pos : 0<floor) :
    (forecast (readsFor (onePool floor pos) I Y L)).sum=
      ((Y.length:Rat)/(floor:Rat))*rowMass L (selectedWeight I) := by
  have rate (i : Fin d) (j : Fin 1) : rateFor (onePool floor pos) Y i j=
      (Y.length:Rat)/(floor:Rat) := by
    have e : j=0 := Fin.ext (by have h := j.isLt; omega)
    have t : Y.filter ((onePool floor pos).allows i j)=Y := by
      apply List.filter_eq_self.mpr
      intro x _
      change (decide ((0:Fin 1)=j) && true)=true
      rw [e]; rfl
    unfold rateFor
    rw [t]
    rfl
  unfold forecast readsFor
  rw [List.map_map]
  change (L.map (fun v => selectedWeight I v*rateFor (onePool floor pos) Y v.guest v.pool)).sum=_
  rw [List.map_congr_left (g:=fun v => ((Y.length:Rat)/(floor:Rat))*selectedWeight I v)
    (fun v _ => by rw [rate,Rat.mul_comm])]
  exact rowMass_scale L (fun v => selectedWeight I v) ((Y.length:Rat)/(floor:Rat))

private theorem rate_bound {d h floor : Nat} (d0 : 0<d) (f0 : 0<floor)
    (scale : 94*d≤100*floor) :
    (h:Rat)/(floor:Rat)≤(50/47:Rat)*density d h := by
  have rs : 94*(d:Rat)≤100*(floor:Rat) := by exact_mod_cast scale
  have dp : 0<(d:Rat) := Rat.natCast_pos.mpr d0
  have fp : 0<(floor:Rat) := Rat.natCast_pos.mpr f0
  have dc := Rat.inv_mul_cancel (d:Rat) (Rat.ne_of_gt dp)
  have fc := Rat.inv_mul_cancel (floor:Rat) (Rat.ne_of_gt fp)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos dp fp)
  unfold density
  have dBound : (d:Rat)≤(50/47:Rat)*(floor:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<94)
    have id : (50/47:Rat)*(floor:Rat)*94=100*(floor:Rat) := by
      calc
        _ = ((50/47:Rat)*94)*(floor:Rat) := by rw [Rat.mul_assoc,Rat.mul_comm (floor:Rat) 94,←Rat.mul_assoc]
        _ = _ := by rw [show (50/47:Rat)*94=100 by decide +kernel]
    rw [id,Rat.mul_comm (d:Rat)]
    exact rs
  have bound := Rat.mul_le_mul_of_nonneg_left dBound (Rat.natCast_nonneg (a:=h))
  rw [show (h:Rat)/(floor:Rat)=(h:Rat)*(floor:Rat)⁻¹ from Rat.div_def _ _,
    show (h:Rat)/(d:Rat)=(h:Rat)*(d:Rat)⁻¹ from Rat.div_def _ _]
  have left : ((h:Rat)*(floor:Rat)⁻¹)*((d:Rat)*(floor:Rat))=(h:Rat)*(d:Rat) := by grind
  have right : ((50/47:Rat)*((h:Rat)*(d:Rat)⁻¹))*((d:Rat)*(floor:Rat))=
      (h:Rat)*((50/47:Rat)*(floor:Rat)) := by grind
  rw [left,right]
  exact bound

private theorem half_density {d h : Nat} (pos : 0<d) (half : h≤d/2) :
    density d h≤(1:Rat)/2 := by
  have cast : 2*(h:Rat)≤(d:Rat) := by exact_mod_cast (show 2*h≤d by omega)
  have dp := Rat.natCast_pos.mpr pos
  have dc := Rat.inv_mul_cancel (d:Rat) (Rat.ne_of_gt dp)
  apply Rat.le_of_mul_le_mul_right _ dp
  unfold density
  rw [Rat.div_def,Rat.mul_assoc,dc,Rat.mul_one]
  apply Rat.le_of_mul_le_mul_right _ (by decide +kernel : (0:Rat)<2)
  rw [Rat.mul_comm (h:Rat)]
  have id : (1/2:Rat)*(d:Rat)*2=(d:Rat) := by
    calc
      _ = ((1/2:Rat)*2)*(d:Rat) := by rw [Rat.mul_assoc,Rat.mul_comm (d:Rat) 2,←Rat.mul_assoc]
      _ = _ := by rw [show (1/2:Rat)*2=1 by decide +kernel,Rat.one_mul]
  rwa [id]

/-- Reuse the already kernel-checked adaptive factorial union bound.
Using A=1.01J gives room for all the .94d entered supports. This
slightly weaker normalization gives .19J cut expansion, ample for
the integral reserve at target p. -/
theorem spread_sample_expansion (R : ForestRun d n) (L : List (SampleFactorial.Site d 1))
    (len : L.length=n) (floor : Nat) (f0 : 0<floor) (size : R.enough floor)
    (d0 : 0<d) (scale : 94*d≤100*floor)
    (J : Rat) (large : 2560≤J)
    (row : ∀ i,J≤guestMass L i ∧ guestMass L i≤(1001:Rat)/1000*J) :
    ∃ tr,R.Reached tr ∧
      ∀ I Y : List (Fin d),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤d/2→
        (19:Rat)/100*J*(I.length:Rat)≤(originalHits L tr I (complementary Y)).sum := by
  let P : PoolLayout d 1 := onePool floor f0
  let A := (101:Rat)/100*J
  have a0 : 2560≤A := by dsimp [A]; grind
  have J0 : 0≤J := by grind
  have fit := one_pool_layout R L len floor f0 size
  have pre (h : Nat) (_h0 : 0<h) (hb : h≤d/2) (I Y : List (Fin d)) (valid : (I,Y)∈squareCuts d h) :
      boundedReads R (readsFor P I Y L) ∧ (forecast (readsFor P I Y L)).sum≤sampleCeiling A d h := by
    obtain ⟨I0,mi,spec⟩ := List.mem_flatMap.mp valid
    obtain ⟨Y0,my,e⟩ := List.mem_map.mp spec
    cases e
    have si := selections_sound mi
    have sy := selections_sound my
    have nd := (List.nodup_finRange _).sublist si.2
    refine ⟨real_layout_read_bound P R L fit _ _,?_⟩
    change (forecast (readsFor (onePool floor f0) I Y L)).sum≤_
    rw [forecast_OnePool,selected_sum _ nd,sy.1]
    have past := rowMass_le I (guestMass L) (fun _ => (1001:Rat)/1000*J)
      (fun i _ => (row i).2)
    rw [rowMass_const,si.1] at past
    have r := rate_bound (h:=h) d0 f0 scale
    have p0 : 0≤(h:Rat)/(floor:Rat) := Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr f0)))
    have hJ : 0≤((1001:Rat)/1000*J)*(h:Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) J0) Rat.natCast_nonneg
    have z := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left past p0)
      (Rat.mul_le_mul_of_nonneg_right r hJ)
    apply Rat.le_trans z
    unfold sampleCeiling sampleRate
    by_cases short : 1000000*h≤d
    · rw [ite_eq_left short]
      have c : ((50:Rat)/47)*((1001:Rat)/1000)≤((101:Rat)/100)*24500 := by decide +kernel
      have coef := Rat.mul_le_mul_of_nonneg_right c
          (Rat.mul_nonneg (Rat.mul_nonneg J0 (Rat.natCast_nonneg (a:=h))) (density_nonneg d h d0))
      dsimp [A]
      grind
    · rw [ite_eq_right short]
      have dh := half_density d0 hb
      have rs := Rat.mul_le_mul_of_nonneg_left dh (by decide +kernel : (0:Rat)≤50/47)
      have sl := Rat.mul_le_mul_of_nonneg_right rs hJ
      apply Rat.le_trans sl
      have rat : ((50:Rat)/47)*(1/2)*(1001/1000)≤(101/100:Rat)*(53/100) := by decide +kernel
      have coef := Rat.mul_le_mul_of_nonneg_right rat (Rat.mul_nonneg J0 (Rat.natCast_nonneg (a:=h)))
      dsimp [A]
      grind
  obtain ⟨tr,legal,good⟩ := sample_good_trace R d0 A a0 (readsFor P · · L) pre
  have length : tr.length=L.length := (reached_length legal).trans len.symm
  refine ⟨tr,legal,?_⟩
  intro I Y Iq Yq eq cap
  by_cases empty : I=[]
  · subst I
    simp [originalHits,Coins.rat_sum_const,Rat.mul_zero]
  · let S := (List.finRange d).filter (fun i => decide (i∈I))
    let T := (List.finRange d).filter (fun i => decide (i∈Y))
    have si : S.Perm I := sorted_subset Iq
    have ty : T.Perm Y := sorted_subset Yq
    have nI : 0<I.length := List.length_pos_iff.mpr empty
    have picked := square_cut_members (List.filter_sublist (p:=fun i => decide (i∈I)))
      si.length_eq (List.filter_sublist (p:=fun i => decide (i∈Y))) (ty.length_eq.trans eq.symm)
    have an := good I.length nI cap S T picked
    rw [readsFor_same_hits,original_hit_perm L tr si ty] at an
    have low := rowMass_le I (fun _ => J) (guestMass L) (fun i _ => (row i).1)
    rw [rowMass_const,←selected_sum I Iq L] at low
    have split := original_split L tr I Y length
    unfold sampleLimit at an
    change (originalHits L tr I Y).sum < (4/5:Rat)*((101/100:Rat)*J)*(I.length:Rat) at an
    have calibrated : (4/5:Rat)*((101/100:Rat)*J)*(I.length:Rat)=
        (808/1000:Rat)*(J*(I.length:Rat)) := by
      rw [←Rat.mul_assoc (4/5:Rat) _,Rat.mul_assoc _ J,show (4/5:Rat)*(101/100)=808/1000 by decide +kernel]
    rw [calibrated] at an
    rw [←split] at low
    rw [Rat.mul_assoc]
    have pos : 0≤J*(I.length:Rat) := Rat.mul_nonneg J0 Rat.natCast_nonneg
    grind

end BHPT.SmallCore.ExceptionalSpread
