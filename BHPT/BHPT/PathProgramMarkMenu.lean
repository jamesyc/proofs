module
public import BHPT.PathProgramMarkMeter

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => hostOrder n
local notation "Wide" => (pathSamplerPrice w K c b (hostOrder n) a)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)

/-- The price is normalized twice: the nominal endpoint multiplicity
is a count, and the sampled forecast has unit total mass. -/
def markMeter : MarkMeter T A.Z.steps B.scale where
  v0 := Nat.succ_pos _
  mass i := ((2*(A.C i).count:Nat):Rat)
  low _ := Rat.natCast_nonneg
  high i := by
    have z : U.rows n≤N := Nat.div_le_self _ _
    have h := A.rows.max_amount i
    rw [A.keep.2.1] at h
    have n3 : 2*(A.C i).count≤3*N := by rw [(A.counts i).1];omega
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr n3

local notation "M" => (A.markMeter B T)

theorem firstUnique : A.rows.first.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp A.rows.distinct).1).1
theorem secondUnique : A.rows.second.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp A.rows.distinct).1).2.1
theorem thirdUnique : A.rows.third.Nodup := (List.nodup_append.mp A.rows.distinct).2.1

def markMenu :=
  (M).rows ++ ((M).columns A.rows.first A.firstUnique ++
    ((M).columns A.rows.second A.secondUnique ++ ((M).columns A.rows.third A.thirdUnique ++
        (M).columns A.rows.rows A.rows.distinct)))

theorem mark_menu_size (v16 : 16≤N) (few : g≤2*N) :
    (A.markMenu B T).length≤N^(3*K+15) := by
  have j (I : List (Fin g)) (nd : I.Nodup) : ((M).columns I nd).length≤3*N^3 := by
    apply Nat.le_trans ((M).column_count I nd)
    have lo := Nat.mul_le_mul_left N (show 1≤N by omega)
    rw [Nat.mul_one] at lo
    have q := Nat.mul_le_mul_left N (show 1+N+N*N≤3*(N*N) by omega)
    rw [Nat.mul_left_comm N 3] at q
    rwa [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (N*N) N]
  have one := j A.rows.first A.firstUnique
  have two := j A.rows.second A.secondUnique
  have three := j A.rows.third A.thirdUnique
  have four := j A.rows.rows A.rows.distinct
  have body : g*N≤2*N^3 := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ few)
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have v : 0<N := by omega
  have r := Nat.pow_le_pow_right (n:=N) v (show 4≤3*K+15 by omega)
  rw [Nat.pow_succ] at r
  have q := Nat.mul_le_mul_left (N^3) v16
  simp only [markMenu,List.length_append,MarkMeter.row_count]
  omega

variable (c0 : 0<c) (a0 : 0<a)
    (prices : PathPrices U n a ζ G)
    (big : pathSamplerCutoff w K c b k a δ≤hostOrder n)

include c0 a0 prices big in
theorem mark_menu_ready (few : g≤2*N) :
    ∀ z∈A.markMenu B T,z.FullBudgets Paint A.Z.reach := by
  have rails := (A.sampler_rails c0 a0 big).1
  have W := (A.sampler_width c0 a0 b).1
  have tags : 3≤Wide := Nat.le_trans (by decide) W.low
  have cost : 6/G.jointFloor≤(Wide:Rat) := by
    rw [prices.floor]
    have m : 6≤6*pathAmp c := by have e := (amp c).1;grind only
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right m
      (Rat.le_of_lt (Rat.inv_pos.mpr (path_floor_pos c0 a0)))) W.room
  have r := (M).row_ready rails A.X.hub B.named A.incidence tags cost
  have j := (M).column_ready rails A.X.hub B.named A.incidence tags cost
  intro z hz
  simp only [markMenu,List.mem_append] at hz
  rcases hz with t|t|t|t|t
  · exact r _ t
  · exact j _ _ few _ t
  · exact j _ _ few _ t
  · exact j _ _ few _ t
  · exact j _ _ few _ t

end BHPT.AtomPrep.Parity.PathOpening
