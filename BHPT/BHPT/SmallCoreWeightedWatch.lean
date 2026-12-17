module
public import BHPT.SmallCoreWeightedRun

@[expose] public section

/-! Reuse the shared exact integer-jump martingale estimates on the
new actual weighted block law. Variance is paid along each entered
history, never by a sum of unrelated worst-case stage maxima. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs Coins Martingale RatBounds

structure CenteredRow {A : List (Fin w)} (L : Law A) (s : Rat) where
  jmp : {a : Fin w // a∈A}→Int
  var : Rat
  var0 : 0≤var
  span : ∀ x,((jmp x).natAbs:Rat)*s≤1/2
  center : L.average (fun x => (jmp x:Rat))=0
  second : L.average (fun x => (jmp x:Rat)*(jmp x:Rat))≤var

theorem CenteredRow.power {A : List (Fin w)} {L : Law A} {s : Rat}
    (D : CenteredRow L s) (s0 : 0≤s) :
    L.average (fun x => (1+s)^D.jmp x)≤1+varianceCap s D.var := by
  have h := L.average_mono _ _ (fun x => power_exact_quadratic (D.jmp x) s s0 (D.span x))
  have eq : (fun x => 1+(D.jmp x:Rat)*s+2*s*s*(D.jmp x:Rat)*(D.jmp x:Rat))=
      (fun x => (1+s*(D.jmp x:Rat))+(2*s*s)*((D.jmp x:Rat)*(D.jmp x:Rat))) := by
    funext x
    grind
  rw [eq,L.average_add,L.average_add,L.average_const,L.average_scale,L.average_scale,
    D.center,Rat.mul_zero,Rat.add_zero] at h
  have e := Rat.mul_le_mul_of_nonneg_left D.second
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) s0) s0)
  exact Rat.le_trans h (Rat.add_le_add_left.mpr e)

inductive Watch (s : Rat) : {n : Nat}→Run w n→Type where
  | finish : Watch s .finish
  | draw {n : Nat} {A : List (Fin w)} {nd : A.Nodup} {L : Law A}
      {next : {a : Fin w // a∈A}→Run w n} (row : CenteredRow L s)
      (rest : ∀ a,Watch s (next a)) : Watch s (.draw A nd L next)

namespace Watch
variable {s : Rat} {R : Run w n}

def ledger : ∀ {n : Nat} {R : Run w n},Watch s R→List (Fin w)→Int×List (Nat×Rat)
  | _,_,.finish,_ => (0,[])
  | _,_,.draw _ _,[] => (0,[])
  | _,_,.draw (A:=A) row rest,x::tr =>
    if h : x∈A then
      let tail := ledger (rest ⟨x,h⟩) tr
      (row.jmp ⟨x,h⟩+tail.1,(0,row.var)::tail.2)
    else (0,[])

theorem positive_variance (T : Watch s R) (tr : List (Fin w)) (live : R.Reached tr) :
    ∀ a∈(T.ledger tr).2,0≤a.2 := by
  induction T generalizing tr with
  | finish => intro a h; cases h
  | @draw n A nd L next row rest ih =>
    cases live with
    | @step _ _ _ _ _ a tr enter =>
      have eq : (Watch.draw (nd:=nd) row rest).ledger (a.val::tr)=
        (row.jmp a+((rest a).ledger tr).1,(0,row.var)::((rest a).ledger tr).2) := by
        simp only [ledger,dite_eq_left a.property]
      rw [eq]
      intro e eh
      rcases List.mem_cons.mp eh with rfl | eh
      · exact row.var0
      · exact ih a tr enter e eh

def scaled (s : Rat) (v : Int×List (Nat×Rat)) : Rat := (1+s)^v.1/(varianceExpense s v.2)

theorem scaled_cons (s : Rat) (s0 : 0≤s) (i j : Int) (f : Rat) (U : List (Nat×Rat)) :
    scaled s (i+j,(0,f)::U)=((1+s)^i/(1+varianceCap s f))*scaled s (j,U) := by
  unfold scaled
  have ne : (1+s:Rat)≠0 := by grind
  simp only [Rat.zpow_add ne,varianceExpense,List.map_cons,List.prod_cons,Rat.div_def,Rat.inv_mul_rev]
  grind

theorem scaled_moment (T : Watch s R) (s0 : 0≤s) :
    R.mean (fun tr => scaled s (T.ledger tr))≤1 := by
  induction T with
  | finish =>
    change (1+s)^(0:Int)/(1:Rat)≤1
    rw [Rat.zpow_zero,Rat.div_def,Rat.mul_inv_cancel _ (by decide : (1:Rat)≠0)]
    exact Rat.le_refl
  | @draw n A nd L next row rest ih =>
    let E := (1+varianceCap s row.var)
    have e0 : 0<E := by
      have v := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) s0) s0) row.var0
      unfold E varianceCap
      grind
    have q0 : 0<(1+s:Rat) := by grind
    have step (a : {x : Fin w // x∈A}) :
        (next a).mean (fun tr => scaled s ((Watch.draw (nd:=nd) row rest).ledger (a.val::tr)))≤
          E⁻¹*(1+s)^row.jmp a := by
      have e : (fun tr => scaled s ((Watch.draw (nd:=nd) row rest).ledger (a.val::tr)))=
          (fun tr => ((1+s)^row.jmp a/E)*scaled s ((rest a).ledger tr)) := by
        funext tr
        simp only [ledger,dite_eq_left a.property,scaled_cons s s0]
        rfl
      rw [e,Run.mean_scale]
      have c : 0≤(1+s)^row.jmp a/E := Rat.mul_nonneg (Rat.le_of_lt (Rat.zpow_pos q0))
        (Rat.le_of_lt (Rat.inv_pos.mpr e0))
      have push := Rat.mul_le_mul_of_nonneg_left (ih a) c
      simp only [Rat.mul_one,Rat.div_def] at push
      rw [Rat.mul_comm E⁻¹]
      exact push
    change L.average (fun a => (next a).mean
      (fun tr => scaled s ((Watch.draw (nd:=nd) row rest).ledger (a.val::tr))))≤_
    apply Rat.le_trans (L.average_mono _ _ step)
    rw [L.average_scale]
    have less := Rat.mul_le_mul_of_nonneg_left (row.power s0) (Rat.le_of_lt (Rat.inv_pos.mpr e0))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt e0)] at less
    exact less

theorem upper_tail (T : Watch s R) (s0 : 0≤s)
    (budget : ∀ tr,R.Reached tr→paidVariance s (T.ledger tr).2≤1/2)
    (t : Int) :
    (1+s)^t*R.mean (fun tr => indicator (decide (t≤(T.ledger tr).1)))≤2 := by
  let q : Rat := 1+s
  have q0 : 0<q := by dsimp [q]; grind
  rw [←Run.mean_scale]
  have comparison := R.mean_mono
      (fun tr => q^t*indicator (decide (t≤(T.ledger tr).1)))
      (fun tr => 2*scaled s (T.ledger tr)) (by
    intro tr live
    let U := (T.ledger tr).2
    let j := (T.ledger tr).1
    have nn := T.positive_variance tr live
    have p0 := varianceExpense_pos s U s0 nn
    have two := variance_expense_le_two s U s0 nn (budget tr live)
    change q^t*indicator (decide (t≤j))≤2*(q^j/(varianceExpense s U))
    by_cases h : t≤j
    · simp only [indicator,decide_eq_true h,ite_true,Rat.mul_one]
      have mono : q^t≤q^j := int_power_mono s s0 h
      have a := Rat.mul_le_mul_of_nonneg_left two (Rat.le_of_lt (Rat.zpow_pos (n:=t) q0))
      have b := Rat.mul_le_mul_of_nonneg_left mono (by decide : (0:Rat)≤2)
      rw [Rat.mul_comm (q^t) 2] at a
      apply Rat.le_of_mul_le_mul_right _ p0
      have eq : (2*(q^j/(varianceExpense s U)))*varianceExpense s U=2*q^j := by
        rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p0)]
      rw [eq]
      exact Rat.le_trans a b
    · simp only [indicator,decide_eq_false h,Bool.false_eq_true,ite_false,Rat.mul_zero]
      exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt (Rat.zpow_pos q0))
        (Rat.le_of_lt (Rat.inv_pos.mpr p0))))
  rw [show R.mean (fun tr => 2*scaled s (T.ledger tr)) =
    2*R.mean (fun tr => scaled s (T.ledger tr)) from R.mean_scale _ 2] at comparison
  have h := Rat.mul_le_mul_of_nonneg_left (T.scaled_moment s0) (by decide : (0:Rat)≤2)
  rw [Rat.mul_one] at h
  exact Rat.le_trans comparison h

end Watch
end BHPT.SmallCore.BlockEligibility.Weighted
