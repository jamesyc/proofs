module
public import BHPT.SmallCoreRoundingBox

@[expose] public section

/-! Exact fractional rows of the dummy augmentation. Disabled optionals
cannot appear at a real vertex even after integral rounding. -/
namespace BHPT.SmallCore.BipartiteCopies.RoundBox

variable {l r p D : Nat} {G : BipartiteCopies l r p} {w : Fin p→Nat}
variable (B : RoundBox G w D)

theorem last_ne_cast {k : Nat} (a : Fin k) : Fin.last k≠a.castSucc := by
  intro h
  have e : k=a.val := congrArg (fun x : Fin (k+1) => x.val) h
  have lt := a.isLt
  omega

theorem optional_at_real {k : Nat} (active : Fin k→Prop) [DecidablePred active]
    (s : Fin k→Nat) (x : Fin k) :
    Series (fun a => if (if active a then a.castSucc else Fin.last k)=x.castSucc then s a else 0) =
      if active x then s x else 0 := by
  have point : (fun a : Fin k => if (if active a then a.castSucc else Fin.last k)=x.castSucc
      then s a else 0) = (fun a => if x=a then (if active x then s x else 0) else 0) := by
    funext a
    by_cases eq : x=a
    · subst a
      by_cases on : active x <;> simp [on,last_ne_cast]
    · have ne : a≠x := fun t => eq t.symm
      by_cases on : active a <;> simp [on,eq,ne,Fin.castSucc_inj,last_ne_cast]
  rw [point,series_point]

private theorem optional_at_dummy {k : Nat} (active : Fin k→Prop) [DecidablePred active]
    (s : Fin k→Nat) (disabledZero : ∀ x, ¬active x → s x=0) :
    Series (fun a => if (if active a then a.castSucc else Fin.last k)=Fin.last k then s a else 0)=0 := by
  have missing : (fun a : Fin k => if (if active a then a.castSucc else Fin.last k)=Fin.last k
      then s a else 0) = fun _ => 0 := by
    funext a
    by_cases on : active a
    · simpa [on] using (ite_eq_right (last_ne_cast a).symm : (if a.castSucc=Fin.last k then s a else 0)=0)
    · simp [on,disabledZero a on]
  rw [missing,series_const,Nat.mul_zero]

theorem split_aug_left (x : Fin (l+1)) :
    B.aug.weightedLeft B.augWeight x =
      Series (fun e : Fin p => if (G.left e).castSucc=x then w e else 0) +
      (Series (fun a : Fin l => if (if B.lowLeft a<B.highLeft a then a.castSucc else Fin.last l)=x
          then B.excessLeft a else 0) +
        (Series (fun b : Fin r => if Fin.last l=x then B.excessRight b else 0) +
         Series (fun e : Fin p => if Fin.last l=x then w e else 0))) := by
  rw [B.aug.weighted_left_series,series_split_fin (l:=p) (r:=l+(r+p)),
    series_split_fin (l:=l) (r:=r+p),series_split_fin (l:=r) (r:=p)]
  simp only [aug,augLeft,augWeight,Fin.addCases_left,Fin.addCases_right]

theorem split_aug_right (y : Fin (r+1)) :
    B.aug.weightedRight B.augWeight y =
      Series (fun e : Fin p => if (G.right e).castSucc=y then w e else 0) +
      (Series (fun a : Fin l => if Fin.last r=y then B.excessLeft a else 0) +
        (Series (fun b : Fin r => if (if B.lowRight b<B.highRight b then b.castSucc else Fin.last r)=y
          then B.excessRight b else 0) +
         Series (fun e : Fin p => if Fin.last r=y then w e else 0))) := by
  rw [B.aug.weighted_right_series,series_split_fin (l:=p) (r:=l+(r+p)),
    series_split_fin (l:=l) (r:=r+p),series_split_fin (l:=r) (r:=p)]
  simp only [aug,augRight,augWeight,Fin.addCases_left,Fin.addCases_right]

theorem aug_left_real (x : Fin l) :
    B.aug.weightedLeft B.augWeight x.castSucc=D*B.highLeft x := by
  rw [B.split_aug_left,optional_at_real,show (if B.lowLeft x<B.highLeft x then B.excessLeft x else 0) =
      B.excessLeft x from by by_cases h : B.lowLeft x<B.highLeft x <;> simp [h,B.excess_left_frozen x]]
  simp only [Fin.castSucc_inj,last_ne_cast,ite_false,series_const,Nat.mul_zero,Nat.add_zero]
  rw [←G.weighted_left_series]
  exact B.excess_left_row x

theorem aug_right_real (y : Fin r) :
    B.aug.weightedRight B.augWeight y.castSucc=D*B.highRight y := by
  rw [B.split_aug_right,optional_at_real,show (if B.lowRight y<B.highRight y then B.excessRight y else 0) =
      B.excessRight y from by by_cases h : B.lowRight y<B.highRight y <;> simp [h,B.excess_right_frozen y]]
  simp only [Fin.castSucc_inj,last_ne_cast,ite_false,series_const,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  rw [←G.weighted_right_series]
  exact B.excess_right_row y

theorem aug_left_dummy :
    B.aug.weightedLeft B.augWeight (Fin.last l)=D*Series B.highRight := by
  rw [B.split_aug_left,optional_at_dummy _ _ B.excess_left_frozen]
  simp only [(last_ne_cast _).symm,ite_false,ite_true,series_const,Nat.mul_zero,Nat.zero_add]
  exact (Nat.add_comm _ _).trans B.excess_right_total

theorem aug_right_dummy :
    B.aug.weightedRight B.augWeight (Fin.last r)=D*Series B.highLeft := by
  rw [B.split_aug_right,optional_at_dummy _ _ B.excess_right_frozen]
  simp only [(last_ne_cast _).symm,ite_false,ite_true,series_const,Nat.mul_zero,Nat.zero_add]
  exact (Nat.add_comm _ _).trans B.excess_left_total

theorem aug_factor : Nonempty (B.aug.Factor B.leftUpper B.rightUpper) := by
  apply B.aug.fraction_to_factor B.augWeight D B.positive B.augCap
  · intro x
    refine Fin.lastCases ?_ (fun a => ?_) x
    · simpa only [leftUpper,Fin.lastCases_last] using B.aug_left_dummy
    · simpa only [leftUpper,Fin.lastCases_castSucc] using B.aug_left_real a
  · intro x
    refine Fin.lastCases ?_ (fun a => ?_) x
    · simpa only [rightUpper,Fin.lastCases_last] using B.aug_right_dummy
    · simpa only [rightUpper,Fin.lastCases_castSucc] using B.aug_right_real a

end BHPT.SmallCore.BipartiteCopies.RoundBox
