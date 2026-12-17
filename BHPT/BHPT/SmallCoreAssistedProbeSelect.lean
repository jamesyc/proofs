module
public import BHPT.SmallCoreAssistedAdaptiveProbe

@[expose] public section

namespace BHPT.SmallCore.Assisted
open Coins Nibble ForestRun
variable {α : Type}

private theorem tally_total (L : List α) (bad : α→Bool) :
    (L.map (fun a => indicator (bad a))).sum=((L.filter bad).length:Rat) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    cases he : bad a <;> simp [indicator,he,Rat.natCast_add,Rat.add_comm,Rat.add_zero]

/-- Find a real draw trace losing fewer than the guard allowance bad
tests. The tests are arbitrary and need not be jointly independent. -/
theorem choose_center_trace (R : ForestRun w n) (tests : List α) (offer : α→List (Fin w))
    (W : List Nat) (length : W.length=n) (good : ∀ t∈tests,enoughHits (offer t) R)
    (c cut : Rat) (c0 : 0<c) (c1 : c≤1/2) (cut0 : 0<cut)
    (allowance : (1:Rat)/20≤cut*c)
    (weights : ∀ b∈W,(b:Rat)*c≤1/2)
    (q : Nat) (total : 1000*q≤W.sum) (count : tests.length≤q) :
    ∃ tr, R.Reached tr ∧
      (((tests.filter (fun t => decide (weightedHits (offer t) W tr<3*q))).length:Nat):Rat)<cut := by
  let bad (x : α) (tr : List (Fin w)) := decide (weightedHits (offer x) W tr<3*q)
  let m (tr : List (Fin w)) := (tests.map (fun t => indicator (bad t tr))).sum
  let z (t : α) := R.mean (fun tr => indicator (bad t tr))
  let d := 1+(44:Rat)*(q:Rat)*c
  have one (t : α) (tm : t∈tests) : d*z t≤1 :=
    adaptive_probe_tail R (offer t) W length (good t tm) c c0 c1 weights q total
  have sum := Coins.rat_sum_map_le tests (fun t => d*z t) (fun _ => 1) one
  rw [rat_sum_map_scale,Coins.rat_sum_const,Rat.mul_one] at sum
  have rate : 0<d := by
    have nn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤44) (Rat.natCast_nonneg (a:=q)))
      (Rat.le_of_lt c0)
    change (0:Rat)<1+44*(q:Rat)*c
    grind
  have bound : (tests.map z).sum<cut := by
    apply Rat.not_le.mp
    intro opp
    have pay := Rat.mul_le_mul_of_nonneg_left opp (Rat.le_of_lt rate)
    have extra := Rat.mul_le_mul_of_nonneg_left allowance
      (Rat.mul_nonneg (by decide : (0:Rat)≤44) (Rat.natCast_nonneg (a:=q)))
    have q0 : 0≤(q:Rat) := Rat.natCast_nonneg
    have all := Rat.natCast_le_natCast.mpr count
    change (1+(44:Rat)*(q:Rat)*c)*cut≤(1+(44:Rat)*(q:Rat)*c)*(tests.map z).sum at pay
    change (1+(44:Rat)*(q:Rat)*c)*(tests.map z).sum≤(tests.length:Rat) at sum
    grind
  have outcome : R.mean m<cut := by
    unfold m
    rw [mean_sum]
    exact bound
  obtain ⟨tr,hit,many⟩ := exists_below R m cut outcome
  exact ⟨tr,hit,by simpa [m,tally_total,bad] using many⟩

/-- The actual paper normalization c=1/(2L) and cut=L/10,
with a finite inequality on Nat weights and no exponential constants. -/
theorem paper_probe_choice (R : ForestRun w n) (tests : List α) (offer : α→List (Fin w))
    (W : List Nat) (length : W.length=n) (good : ∀ t∈tests,enoughHits (offer t) R)
    (L : Nat) (L0 : 0<L) (weights : ∀ b∈W,b≤L)
    (q : Nat) (total : 1000*q≤W.sum) (count : tests.length≤q) :
    ∃ tr, R.Reached tr ∧
      (((tests.filter (fun t => decide (weightedHits (offer t) W tr<3*q))).length:Nat):Rat)<
      (L:Rat)/10 := by
  let c := ((2:Rat)*(L:Rat))⁻¹
  let cut := (L:Rat)/10
  have lp : (0:Rat)<(L:Rat) := Rat.natCast_pos.mpr L0
  have lge : (1:Rat)≤(L:Rat) := by
    exact Rat.natCast_le_natCast.mpr (show 1≤L by omega)
  have l2 : (0:Rat)<2*(L:Rat) := by grind
  have c0 : 0<c := Rat.inv_pos.mpr l2
  have cut0 : 0<cut := by
    unfold cut
    rw [Rat.div_def]
    exact Rat.mul_pos lp (by decide +kernel)
  have cancel : c*(2*(L:Rat))=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt l2)
  have fixed (b : Nat) (bL : b≤L) : (b:Rat)*c≤1/2 := by
    apply Rat.le_of_mul_le_mul_right _ l2
    have hb := Rat.natCast_le_natCast.mpr bL
    grind
  have c1 : c≤1/2 := by
    have h := fixed 1 (show 1≤L by omega)
    simpa using h
  have cutC : (1:Rat)/20≤cut*c := by
    have eq : cut=(L:Rat)*(1/10:Rat) := by unfold cut; rw [Rat.div_def,Rat.div_def,Rat.one_mul]
    rw [eq]
    grind
  exact choose_center_trace R tests offer W length good c cut c0 c1 cut0 cutC
    (fun b hm => fixed b (weights b hm)) q total count

end BHPT.SmallCore.Assisted
