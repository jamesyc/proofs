module
public import BHPT.PathProgramPaidP3

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "V" => (N:Rat)
local notation "Meter" => (A.markMeter B T)

theorem endpoint_rate (i : Fin g) : V*(Meter).beta i=(2*((A.C i).count:Rat))/V := by
  have vn : 0<V := Rat.natCast_pos.mpr (Nat.succ_pos _)
  change V*(((2*(A.C i).count:Nat):Rat)/V/V)=2*((A.C i).count:Rat)/V
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_comm V,Rat.div_mul_cancel (Rat.ne_of_gt vn)]

private theorem actual_end_sum (J : List (Fin g)) (r : Nat)
    (sizes : ∀ i∈J,(A.C i).count=r) :
    V*(J.map (Meter).beta).sum=((2*r*J.length:Nat):Rat)/V := by
  rw [←rat_sum_map_scale,List.map_congr_left (fun i hi=>(A.endpoint_rate B T i).trans
    (by rw [sizes i hi])),rat_sum_const,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,Rat.div_def]
  grind only

theorem endpoint_group_centers :
    V*(A.rows.first.map (Meter).beta).sum=((2*U.rows n*U.middle n:Nat):Rat)/V ∧
    V*(A.rows.second.map (Meter).beta).sum=((2*U.long n*U.long n:Nat):Rat)/V ∧
    V*(A.rows.third.map (Meter).beta).sum=((2*U.rows n*U.short n:Nat):Rat)/V ∧
    V*(A.rows.rows.map (Meter).beta).sum=
      ((2*U.rows n*U.middle n+2*U.long n*U.long n+2*U.rows n*U.short n:Nat):Rat)/V := by
  have q₀ : V*(A.rows.first.map (Meter).beta).sum=((2*U.rows n*U.middle n:Nat):Rat)/V := by
    rw [←A.first]
    exact A.actual_end_sum B T A.rows.first (U.rows n) (fun i hi=>
      (A.counts i).1.trans ((A.rows.in_first hi).1.trans A.keep.2.1))
  have q₁ : V*(A.rows.second.map (Meter).beta).sum=((2*U.long n*U.long n:Nat):Rat)/V := by
    exact (A.actual_end_sum B T A.rows.second (U.long n) (fun i hi=>
      (A.counts i).1.trans ((A.rows.in_second hi).1.trans A.second))).trans (by rw [A.second])
  have q₂ : V*(A.rows.third.map (Meter).beta).sum=((2*U.rows n*U.short n:Nat):Rat)/V := by
    rw [←A.third]
    exact A.actual_end_sum B T A.rows.third (U.rows n) (fun i hi=>
      (A.counts i).1.trans ((A.rows.in_third hi).1.trans A.keep.2.1))
  refine ⟨q₀,q₁,q₂,?_⟩
  rw [Groups.rows,List.map_append,List.map_append,List.sum_append,List.sum_append,
    Rat.mul_add,Rat.mul_add,q₀,q₁,q₂,Rat.natCast_add,Rat.natCast_add]
  simp only [Rat.div_def,Rat.add_mul]

end BHPT.AtomPrep.Parity.PathOpening
