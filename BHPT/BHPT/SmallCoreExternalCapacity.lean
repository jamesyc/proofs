module
public import BHPT.SmallCoreExternalTable
public import BHPT.SmallCoreRegularCut
public import BHPT.SmallCoreRegularPrimaryResidual

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs BlockEligibility SampleFactorial.Tickets

namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- Paid labels plus precisely the two neighboring blocks reserved
for cyclic balancing. No extra layers for partially used heads. -/
def allowance := Z.fringeLabels.length+2*width n R

theorem fringe_bound : (Z.fringeLabels.length:Rat)≤3*β*(n:Rat) := by
  have u := Z.fringe
  simp only [fringeLabels,activeFringe,List.length_append,List.length_map,List.length_finRange]
  rw [show (excluded F m D).length+(Z.chosen.donors.flatten.length+Z.roster.debris.length)+p=
     Z.chosen.donors.flatten.length+Z.roster.debris.length+((excluded F m D).length+p) by omega]
  exact u

theorem allowance_low (q : Scale n R δ) (thin : 40*BlockClass.theta R≤β)
    (cheap : 1000*β≤1) : (Z.allowance:Rat)+1≤(n:Rat)/200 := by
  have a := Z.fringe_bound
  have b := Z.roster.small
  have n0 := Rat.natCast_pos.mpr q.npos
  have b' := Rat.mul_le_mul_of_nonneg_right thin (Rat.le_of_lt n0)
  have t := Rat.mul_le_mul_of_nonneg_right cheap (Rat.le_of_lt n0)
  have lots : 1000000≤(n:Rat) := by
    have c := q.enough
    have d := q.many
    have e := q.big
    have z := Rat.natCast_le_natCast.mpr (show 1000000≤n by omega)
    push_cast at z
    exact z
  have d0 : 0≤(Z.roster.debris.length:Rat) := Rat.natCast_nonneg
  rw [Rat.natCast_add] at b
  unfold allowance
  push_cast
  grind

def row (B : List (Fin (m+1))) (bm : B∈Z.chosen.donors++Z.chosen.regular) : Row G n R δ B :=
  Z.roster.rows B (Z.chosen.split.mem_iff.mp bm)

theorem row_member {B : List (Fin (m+1))} (bm : B∈Z.chosen.donors++Z.chosen.regular)
    {x : Fin (m+1)} (h : x∈B) : x∈kept F m D :=
  Z.roster.cover.mem_iff.mp (List.mem_append_left _
    (List.mem_flatten_of_mem (Z.chosen.split.mem_iff.mp bm) h))

theorem row_mean (q : Scale n R δ) (a : Accepted G n R (kept F m D))
    {B : List (Fin (m+1))} (bm : B∈Z.chosen.donors++Z.chosen.regular) :
    (n:Rat)/2≤exactMean (BlockClass.originalBlock G B (Z.row B bm).len) :=
  DiffuseOwner.exactMean_ge _ q.wpos _
    (fun i => a.lower _ (Z.row_member bm (List.get_mem B (Fin.cast (Z.row B bm).len.symm i))))

theorem unspent (q : Scale n R δ) (a : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    {B : List (Fin (m+1))} (bm : B∈Z.chosen.donors++Z.chosen.regular) :
    let t := exactMean (BlockClass.originalBlock G B (Z.row B bm).len)
    Z.allowance≤reserveSize t ∧ (16:Rat)/25*t≤((reserveSize t-Z.allowance:Nat):Rat) := by
  intro t
  have h : (n:Rat)/2≤t := Z.row_mean q a bm
  have n0 := Rat.natCast_pos.mpr q.npos
  have room := Z.allowance_low q thin cheap
  have upper := reserve_size_upper t (by grind)
  have count : Z.allowance≤reserveSize t := Rat.natCast_le_natCast.mp (by grind)
  refine ⟨count,?_⟩
  have sum := congrArg (fun x : Nat => (x:Rat)) (Nat.sub_add_cancel count)
  rw [Rat.natCast_add] at sum
  grind
end Layout
end BHPT.SmallCore.Regular
