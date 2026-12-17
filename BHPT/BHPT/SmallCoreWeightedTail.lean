module
public import BHPT.SmallCoreWeightedScore
public import BHPT.DyadicTailScale

@[expose] public section

namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs Coins Martingale RatBounds Nibble

namespace CenteredRow
def negate {A : List (Fin w)} {L : Law A} {s : Rat} (D : CenteredRow L s) : CenteredRow L s where
  jmp := fun x => -D.jmp x
  var := D.var
  var0 := D.var0
  span := fun x => by simpa only [Int.natAbs_neg] using D.span x
  center := by
    have eq (x : {a : Fin w // a∈A}) : (((-D.jmp x : Int):Rat))=(-1:Rat)*(D.jmp x:Rat) := by
      rw [Rat.intCast_neg]
      grind
    rw [L.average_eq _ _ eq,L.average_scale,D.center,Rat.mul_zero]
  second := by
    have eq (x : {a : Fin w // a∈A}) :
        (((-D.jmp x : Int):Rat))*(((-D.jmp x : Int):Rat))=(D.jmp x:Rat)*(D.jmp x:Rat) := by
      rw [Rat.intCast_neg]
      grind
    rw [L.average_eq _ _ eq]
    exact D.second
end CenteredRow

namespace Watch
variable {s : Rat} {R : Run w n}

def negate : ∀ {n : Nat} {R : Run w n},Watch s R→Watch s R
  | _,_,.finish => .finish
  | _,_,.draw row tail => .draw row.negate (fun a => negate (tail a))

theorem negate_ledger (T : Watch s R) (tr : List (Fin w)) (live : R.Reached tr) :
    T.negate.ledger tr=(- (T.ledger tr).1,(T.ledger tr).2) := by
  induction T generalizing tr with
  | finish => rfl
  | @draw n A nd L next J tail ih =>
    cases live with
    | @step _ _ _ _ _ a tr arrived =>
      simp only [negate,ledger,dite_eq_left a.property,CenteredRow.negate,ih a tr arrived,Int.neg_add]

end Watch

namespace Score
variable {B : Rat} {R : Run w n}

theorem dyadic_bankroll (N K k : Nat) (z : Rat) (z0 : 0<z) (k0 : 0<k)
    (cleared : (cut k (z/(dyadicOrder N K:Rat)):Rat)=(k:Rat)*(z/(dyadicOrder N K:Rat))) :
    (2:Rat)^dyadicOrder N K≤(1+(dyadicScale N K z z0).scale/(k:Rat))^(cut k z) := by
  let p := dyadicOrder N K
  let a := cut k (z/(p:Rat))
  let s := (dyadicScale N K z z0).scale/(k:Rat)
  have P0 : 0<(p:Rat) := Rat.natCast_pos.mpr (dyadicScale N K z z0).order0
  have K0 := Rat.natCast_pos.mpr k0
  have a0 : (0:Rat)≤(a:Rat) := by
    rw [cleared]
    exact Rat.mul_nonneg (Rat.le_of_lt K0)
      (Rat.mul_nonneg (Rat.le_of_lt z0) (Rat.le_of_lt (Rat.inv_pos.mpr P0)))
  have ai : 0≤a := Rat.intCast_nonneg.mp a0
  have s0 : 0≤s := Rat.mul_nonneg (dyadicScale N K z z0).scale0 (Rat.le_of_lt (Rat.inv_pos.mpr K0))
  have eq : (a:Rat)*s=1 := by
    rw [cleared]
    change (k:Rat)*(z/(p:Rat))*(((p:Rat)/z)/(k:Rat))=1
    have d := Rat.mul_inv_cancel z (Rat.ne_of_gt z0)
    have e := Rat.inv_mul_cancel (p:Rat) (Rat.ne_of_gt P0)
    have f := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt K0)
    simp only [Rat.div_def] at *
    grind
  have exactT : cut k z=(p:Int)*a := by
    unfold cut
    have frac := Rat.div_mul_cancel (a:=z) (Rat.ne_of_gt P0)
    have e : (k:Rat)*z=(((p:Int)*a : Int):Rat) := by
      rw [Rat.intCast_mul,Rat.intCast_natCast,cleared]
      grind
    rw [e,Rat.floor_intCast]
  have castA : (a.toNat:Rat)=(a:Rat) := by rw [←Rat.intCast_natCast,Int.toNat_of_nonneg ai]
  have q0 : 0<(1+s:Rat) := by grind
  have h : (2:Rat)≤(1+s)^a.toNat := Rat.le_trans
    (by rw [castA,eq]; decide +kernel) (RatBounds.power_lower _ s0)
  have h' := DiffuseOwner.rat_pow_mono (by decide : (0:Rat)≤2) h p
  rw [←MaskCoins.pow_mul_rat (Rat.ne_of_gt q0)] at h'
  have np : ((p:Int)*a)=((a.toNat*p:Nat):Int) := by rw [Int.natCast_mul,Int.toNat_of_nonneg ai,Int.mul_comm]
  rw [exactT,np,Rat.zpow_natCast]
  exact h'

/-- One source grid is cleared explicitly from all entered rational
scores. The grid has no effect on the cutoff as its denominators
cancel in the proportional dyadic exponential weight. -/
theorem signed_dyadic_tail (T : Score B R) (z : Rat) (z0 : 0<z) (N K : Nat) (B0 : 0≤B)
    (span : B*(dyadicScale N K z z0).scale≤1/2)
    (vBound : ∀ tr,R.Reached tr→2*(dyadicScale N K z z0).scale*(dyadicScale N K z z0).scale*
      B*(T.observed tr).2≤1/2) :
    (2:Rat)^dyadicOrder N K*R.mean (fun tr => indicator (decide (z≤(T.observed tr).1)))≤2 ∧
      (2:Rat)^dyadicOrder N K*R.mean (fun tr => indicator (decide (z≤-(T.observed tr).1)))≤2 := by
  let p := dyadicOrder N K
  let s := (dyadicScale N K z z0).scale
  obtain ⟨k,k0,clear⟩ := finite_clear (z::(z/(p:Rat))::T.cells)
  have aSp : ((cut k (z/(p:Rat))):Rat)=(k:Rat)*(z/(p:Rat)) :=
    clear _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have zSp : (cut k z:Rat)=(k:Rat)*z := clear _ List.mem_cons_self
  have kPos := Rat.natCast_pos.mpr k0
  have s0 : 0≤s := (dyadicScale N K z z0).scale0
  let M := T.makeWatch s k k0 s0 B0 span (fun v has => clear v (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ has)))
  have ss : 0≤s/(k:Rat) := Rat.mul_nonneg s0 (Rat.le_of_lt (Rat.inv_pos.mpr kPos))
  have G := dyadic_bankroll N K k z z0 k0 aSp
  have c (tr : List (Fin w)) (live : R.Reached tr) :
      decide (cut k z≤(M.run.ledger tr).1)=decide (z≤(T.observed tr).1) := by
    apply decide_eq_decide.mpr
    rw [←Rat.intCast_le_intCast,zSp,M.center tr live]
    exact ⟨fun h => Rat.le_of_mul_le_mul_left h kPos,fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt kPos)⟩
  have d (tr : List (Fin w)) (live : R.Reached tr) :
      decide (cut k z≤(M.run.negate.ledger tr).1)=decide (z≤-(T.observed tr).1) := by
    apply decide_eq_decide.mpr
    rw [←Rat.intCast_le_intCast,M.run.negate_ledger tr live,Rat.intCast_neg,zSp,M.center tr live,
      ←Rat.mul_neg]
    exact ⟨fun h => Rat.le_of_mul_le_mul_left h kPos,fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt kPos)⟩
  have budget (tr : List (Fin w)) (live : R.Reached tr) :
      paidVariance (s/(k:Rat)) (M.run.ledger tr).2≤1/2 := by
    rw [M.budget tr live]
    exact vBound tr live
  have negBudget (tr : List (Fin w)) (live : R.Reached tr) :
      paidVariance (s/(k:Rat)) (M.run.negate.ledger tr).2≤1/2 := by
    rw [M.run.negate_ledger tr live]
    exact budget tr live
  have pos0 (f : List (Fin w)→Bool) : 0≤R.mean (fun tr => indicator (f tr)) := by
    have low := R.mean_mono (fun _ => 0) (fun tr => indicator (f tr)) (by intro tr _; cases f tr <;> decide)
    rwa [R.mean_const] at low
  have conserv (f g : List (Fin w)→Bool) (eq : ∀ tr,R.Reached tr→f tr=g tr) :
      R.mean (fun tr => indicator (f tr))≤R.mean (fun tr => indicator (g tr)) :=
    R.mean_mono _ _ (fun tr live => by rw [eq tr live]; exact Rat.le_refl)
  constructor
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right G (pos0 _)) (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (conserv _ _ (fun tr live => (c tr live).symm))
        (Rat.le_of_lt (Rat.zpow_pos (by grind : 0<1+s/(k:Rat)))))
      (M.run.upper_tail ss budget (cut k z)))
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right G (pos0 _)) (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (conserv _ _ (fun tr live => (d tr live).symm))
        (Rat.le_of_lt (Rat.zpow_pos (by grind : 0<1+s/(k:Rat)))))
      (M.run.negate.upper_tail ss negBudget (cut k z)))

end Score
end BHPT.SmallCore.BlockEligibility.Weighted
