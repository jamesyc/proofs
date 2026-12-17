module
public import BHPT.SmallCoreRegularDonors

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan
variable {F : Family m} {n R : Nat} {δ : Rat}
variable {L : List (Fin m)}

def light (F : Family m) (n : Nat) (η : Rat) (i : Fin m) : Bool :=
  decide (((F i).size:Rat)≤(1+η/8)*(n:Rat))

/-- Pay the threshold once for each record: light records are charged to
their own IDs, the rest to their true size. No independence is used. -/
private theorem threshold_count (F : Family m) (L : List (Fin m)) (n : Nat) (η : Rat) :
    (1+η/8)*(n:Rat)*(L.length:Rat) ≤
    ((L.map (fun i => (F i).size)).sum:Rat)+
       (1+η/8)*(n:Rat)*((L.filter (light F n η)).length:Rat) := by
  induction L with
  | nil => simp;grind
  | cons i L ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons]
    split
    · rw [List.length_cons]
      push_cast
      have sz : 0≤((F i).size:Rat) := Rat.natCast_nonneg
      grind
    · rename_i miss
      simp only [light,decide_eq_true_eq] at miss
      push_cast
      grind

/-- Rounded means and the loss of giant bins incur one explicit offset. -/
theorem light_count (F : Family m) (L : List (Fin m)) (n : Nat) (η : Rat)
    (n0 : 0<n) (v : Nat) (budget : (L.map (fun i => (F i).size)).sum≤(L.length+v)*n) :
    η/8*(L.length:Rat)≤(v:Rat)+(1+η/8)*((L.filter (light F n η)).length:Rat) := by
  have h := threshold_count F L n η
  have m' := Rat.natCast_le_natCast.mpr budget
  rw [Rat.natCast_mul,Rat.natCast_add] at m'
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr n0)
  grind

namespace Roster
variable (A : Roster F n R δ L)

theorem far (p : Scale n R δ) (η β : Rat)
    (step : BlockClass.precision R≤η/8) (small : 40*BlockClass.theta R≤β)
    (supply : 2*(1+η/8)*β≤η/16) (many : n≤L.length)
    (v : Nat) (loss : (v:Rat)≤η/16*(n:Rat))
    (budget : (L.map (fun i => (F i).size)).sum≤(L.length+v)*n)
    (u : Nat) (pair : (u:Rat)+BlockClass.theta R*(n:Rat)≤β*(n:Rat)) :
    ∃ c : Choice A (light F n η) (β*(n:Rat)),
      (c.donors.flatten.length:Rat)≤(3/2)*β*(n:Rat) ∧
      ((c.donors.flatten.length+A.debris.length+u:Nat):Rat)≤3*β*(n:Rat) ∧
      ∀ i∈c.donors.flatten,((F i).size:Rat)≤(1+η/4)*(n:Rat) := by
  have n0 := Rat.natCast_pos.mpr p.npos
  have nn := Rat.le_of_lt n0
  have r0 := BlockClass.precision_pos p.Rpos
  have h0 : 0<η/8 := by grind
  have β0 : 0<β := by have z := BlockClass.theta_pos p.Rpos;grind
  have room := A.small
  have tiny := Rat.mul_le_mul_of_nonneg_right small nn
  rw [Rat.natCast_add] at room
  have w0 : 0≤(width n R:Rat) := Rat.natCast_nonneg
  have d0 : 0≤(A.debris.length:Rat) := Rat.natCast_nonneg
  have enough : β*(n:Rat)+(A.debris.length:Rat)≤((L.filter (light F n η)).length:Rat) := by
    have t0 : 0<1+η/8 := by grind
    have h := light_count F L n η p.npos v budget
    have wide := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr many) (Rat.le_of_lt h0)
    have ample := Rat.mul_le_mul_of_nonneg_right supply nn
    have dr : (A.debris.length:Rat)≤β*(n:Rat) := by grind
    have cost := Rat.mul_le_mul_of_nonneg_left dr (Rat.le_of_lt t0)
    apply Rat.le_of_mul_le_mul_left _ t0
    grind
  obtain ⟨c⟩ := A.choose (light F n η) _ (Rat.le_of_lt (Rat.mul_pos β0 n0)) enough
  have cap := c.high
  refine ⟨c,by grind,?_,?_⟩
  · push_cast
    grind
  intro i hi
  obtain ⟨B,bm,im⟩ := List.mem_flatten.mp hi
  obtain ⟨j,jm,low⟩ := c.selected B bm
  have diam := (A.rows B (c.split.mem_iff.mp (List.mem_append_left _ bm))).diameter p i im j jm
  have t := Rat.mul_le_mul_of_nonneg_right step nn
  have lo := of_decide_eq_true low
  grind

theorem near (p : Scale n R δ) (β : Rat) (small : 40*BlockClass.theta R≤β)
    (tiny : 2*β≤1) (many : n≤L.length) (u : Nat)
    (pair : (u:Rat)+BlockClass.theta R*(n:Rat)≤β*(n:Rat)) :
    ∃ c : Choice A (fun _ => true) (β*(n:Rat)),
      (c.donors.flatten.length:Rat)≤(3/2)*β*(n:Rat) ∧
      ((c.donors.flatten.length+A.debris.length+u:Nat):Rat)≤3*β*(n:Rat) := by
  have n0 := Rat.natCast_pos.mpr p.npos
  have β0 : 0<β := by have z := BlockClass.theta_pos p.Rpos;grind
  have room := A.small
  rw [Rat.natCast_add] at room
  have thin := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt n0)
  have u0 : 0≤(u:Rat) := Rat.natCast_nonneg
  have w0 : 0≤(width n R:Rat) := Rat.natCast_nonneg
  have d0 : 0≤(A.debris.length:Rat) := Rat.natCast_nonneg
  have enough : β*(n:Rat)+(A.debris.length:Rat)≤((L.filter (fun _ => true)).length:Rat) := by
    have ll := Rat.natCast_le_natCast.mpr many
    have sz := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt n0)
    rw [List.filter_eq_self.mpr (by simp)]
    grind
  obtain ⟨c⟩ := A.choose (fun _ => true) _ (Rat.le_of_lt (Rat.mul_pos β0 n0)) enough
  have cap := c.high
  refine ⟨c,by grind,?_⟩
  push_cast
  grind
end Roster
end BHPT.SmallCore.Regular
