module
public import BHPT.PathProgramRates

@[expose] public section
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
  {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
  (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)

def quota (i : Fin g) : Nat :=
  U.slack n + (if i ∈ A.rows.third then 6 else 10)*(A.C i).count +
    (A.deck.batch.rows i).gone.length

theorem quota_bounds (i : Fin g) :
    U.slack n ≤ A.quota i ∧ 2*A.quota i ≤ 3*U.slack n := by
  have e := (A.counts i).1
  have b := A.rows.max_amount i
  rw [A.keep.2.1] at b
  have p := (U.rounds n).1
  have g0 := (A.deck.batch.rows i).cap
  have j := (U.row_sizes A.big).2.2.1
  unfold quota
  split <;> omega

theorem quota_first {i} (t : i∈A.rows.first) :
    A.quota i=U.slack n+10*U.rows n := by
  have loc : i∈A.rows.rows := List.mem_append_left _ (List.mem_append_left _ t)
  have e := (A.deck.protected_source (A.keep.1 loc)).2
  have m : i∉A.rows.third := fun q => (List.nodup_append.mp A.rows.distinct).2.2 _ (List.mem_append_left _ t) _ q rfl
  rw [quota, ite_eq_right m, (A.counts i).1, (A.rows.in_first t).1, A.keep.2.1,e]
  rfl

theorem quota_second {i} (t : i∈A.rows.second) :
    A.quota i=U.slack n+10*U.long n := by
  have loc : i∈A.rows.rows := List.mem_append_left _ (List.mem_append_right _ t)
  have e := (A.deck.protected_source (A.keep.1 loc)).2
  have m : i∉A.rows.third := fun q => (List.nodup_append.mp A.rows.distinct).2.2 _ (List.mem_append_right _ t) _ q rfl
  rw [quota, ite_eq_right m, (A.counts i).1, (A.rows.in_second t).1, A.second,e]
  rfl

theorem quota_third {i} (t : i∈A.rows.third) :
    A.quota i=U.slack n+6*U.rows n := by
  have loc : i∈A.rows.rows := List.mem_append_right _ t
  have e := (A.deck.protected_source (A.keep.1 loc)).2
  rw [quota, ite_eq_left t, (A.counts i).1, (A.rows.in_third t).1, A.keep.2.1,e]
  rfl

theorem quota_other {i} (t : i∉A.rows.rows) :
    A.quota i=U.slack n+(A.deck.batch.rows i).gone.length := by
  have m : A.rows.amount i=0 := by
    apply Classical.byContradiction
    intro p
    exact t (A.rows.active (by omega))
  rw [quota, (A.counts i).1,m,Nat.mul_zero,Nat.add_zero]

def quotaRate (a : Rat) (i : Fin g) : Rat :=
  (A.quota i:Rat)/(N:Rat)+a


theorem rate_bounds (prices : PathPrices U n a ζ G) (a0 : 0<a) (as : a≤pathLower U) (i : Fin g) :
    0≤A.quotaRate a i ∧ A.quotaRate a i≤G.broad := by
  have p0 : 0<N := by unfold hostOrder;omega
  have p := Rat.natCast_pos.mpr p0
  have nf := (U.stocks A.big).slack
  have slots := A.quota_bounds i
  have b : U.u ≤ U.v*U.v := Nat.le_trans (by have := U.monotone;omega)
    (Nat.le_mul_of_pos_left _ U.positive.2.1)
  have q : 2*N≤4*(U.v*U.v)*U.slack n := by
    have h := Nat.mul_le_mul_right (U.slack n) b
    rw [Nat.mul_assoc] at nf ⊢
    omega
  have den := Rat.natCast_pos.mpr (Nat.mul_pos (by decide : 0<4) (Nat.mul_pos U.positive.2.1 U.positive.2.1))
  have al : a * ((4*(U.v*U.v):Nat):Rat) ≤ 1 := by
    have z := Rat.mul_le_mul_of_nonneg_right as (Rat.le_of_lt den)
    rwa [pathLower,Rat.inv_mul_cancel _ (Rat.ne_of_gt den)] at z
  have bs := Rat.natCast_le_natCast.mpr q
  rw [Rat.natCast_mul, Rat.natCast_ofNat,Rat.natCast_mul] at bs
  have st := Rat.natCast_le_natCast.mpr slots.2
  rw [Rat.natCast_mul, Rat.natCast_ofNat,Rat.natCast_mul,Rat.natCast_ofNat] at st
  have half : 2*a*(N:Rat)≤(U.slack n:Rat) := by
    have j := Rat.mul_le_mul_of_nonneg_left bs (Rat.le_of_lt a0)
    have h := Rat.mul_le_mul_of_nonneg_right al (Rat.natCast_nonneg (a:=U.slack n))
    grind only
  unfold quotaRate
  refine ⟨Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p))) (Rat.le_of_lt a0),?_⟩
  apply Rat.le_of_mul_le_mul_right _ p
  rw [prices.broad,pathBroad,Orders.broad, Rat.natCast_mul, Rat.natCast_ofNat,
    Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt p), Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind only

end BHPT.AtomPrep.Parity.PathOpening
