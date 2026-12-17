module
public import BHPT.SmallCoreWeightedWatch

@[expose] public section

/-! Actual centered scores on the weighted native law. Their variance
is bounded by jump ceiling times the entered mean, so small physical
loads obtain the right predictable-variance gain. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs Coins Martingale RatBounds

structure ScoreRow (A : List (Fin w)) (B : Rat) where
  value : {x : Fin w // x∈A}→Rat
  range : ∀ x,0≤value x ∧ value x≤B

def ScoreRow.mu {A : List (Fin w)} {B : Rat} (D : ScoreRow A B) (L : Law A) : Rat :=
  L.average D.value

theorem ScoreRow.mu_range {A : List (Fin w)} {B : Rat} (D : ScoreRow A B) (L : Law A) :
    0≤D.mu L ∧ D.mu L≤B := by
  have low := L.average_mono (fun _ => 0) D.value (fun x => (D.range x).1)
  have hi := L.average_mono D.value (fun _ => B) (fun x => (D.range x).2)
  rw [L.average_const] at low hi
  exact ⟨low,hi⟩

theorem ScoreRow.centered_range {A : List (Fin w)} {B : Rat} (D : ScoreRow A B) (L : Law A)
    (x : {x : Fin w // x∈A}) : -(B:Rat)≤D.value x-D.mu L ∧ D.value x-D.mu L≤B := by
  have h := D.mu_range L
  have x' := D.range x
  exact ⟨by grind,by grind⟩

theorem ScoreRow.centered_mean {A : List (Fin w)} {B : Rat} (D : ScoreRow A B) (L : Law A) :
    L.average (fun x => D.value x-D.mu L)=0 := by
  have e (x : {x : Fin w // x∈A}) : D.value x-D.mu L=D.value x+(-(D.mu L)) := by grind
  rw [L.average_eq _ _ e,L.average_add,L.average_const]
  exact Rat.add_neg_cancel _

theorem ScoreRow.centered_second {A : List (Fin w)} {B : Rat} (D : ScoreRow A B) (L : Law A) :
    L.average (fun x => (D.value x-D.mu L)*(D.value x-D.mu L))≤B*D.mu L := by
  have rel (x : {x : Fin w // x∈A}) : D.value x*D.value x≤B*D.value x :=
    Rat.mul_le_mul_of_nonneg_right (D.range x).2 (D.range x).1
  have v := L.average_mono _ _ rel
  rw [L.average_scale] at v
  have decomp (x : {x : Fin w // x∈A}) :
      (D.value x-D.mu L)*(D.value x-D.mu L)=
        (D.value x*D.value x+ (-(2*D.mu L))*D.value x)+D.mu L*D.mu L := by grind
  rw [L.average_eq _ _ decomp,L.average_add,L.average_add,L.average_scale,L.average_const]
  have μ0 := (D.mu_range L).1
  have low := Rat.mul_nonneg μ0 μ0
  change L.average (fun x => D.value x*D.value x)+( -(2*D.mu L))*D.mu L+D.mu L*D.mu L≤B*D.mu L
  change L.average (fun x => D.value x*D.value x)≤B*D.mu L at v
  grind

private theorem int_abs_in_box (x : Int) (B : Rat) (box : -B≤(x:Rat) ∧ (x:Rat)≤B) :
    (x.natAbs:Rat)≤B := by
  cases x with
  | ofNat n => exact box.2
  | negSucc n =>
    have e : (Int.negSucc n:Rat)=-((n+1:Nat):Rat) := by
      rw [show Int.negSucc n=-((n+1:Nat):Int) by omega,Rat.intCast_neg,Rat.intCast_natCast]
    have h := box.1
    rw [e] at h
    change ((n+1:Nat):Rat)≤B
    grind

def ScoreRow.integer_stage {A : List (Fin w)} {B s : Rat} (D : ScoreRow A B)
    (L : Law A) (k : Nat) (k0 : 0<k) (s0 : 0≤s) (B0 : 0≤B) (span : B*s≤1/2)
    (grid : ∀ x,((cut k (D.value x-D.mu L)):Rat)=(k:Rat)*(D.value x-D.mu L)) :
    CenteredRow L (s/(k:Rat)) := by
  let val (x : {a : Fin w // a∈A}) := cut k (D.value x-D.mu L)
  let V : Rat := (k:Rat)*(k:Rat)*(B*D.mu L)
  refine ⟨val,V,Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    (Rat.mul_nonneg B0 (D.mu_range L).1),?_,?_,?_⟩
  · intro a
    have kP := Rat.natCast_pos.mpr k0
    have box := D.centered_range L a
    have lower := Rat.mul_le_mul_of_nonneg_left box.1 (Rat.le_of_lt kP)
    have upper := Rat.mul_le_mul_of_nonneg_left box.2 (Rat.le_of_lt kP)
    have eq : (val a:Rat)=(k:Rat)*(D.value a-D.mu L) := grid a
    have both : -((k:Rat)*B)≤(val a:Rat) ∧ (val a:Rat)≤(k:Rat)*B := by
      rw [eq]
      exact ⟨by grind,upper⟩
    have bound := int_abs_in_box (val a) _ both
    have e := Rat.mul_le_mul_of_nonneg_right bound
      (Rat.mul_nonneg s0 (Rat.le_of_lt (Rat.inv_pos.mpr kP)))
    have div : ((k:Rat)*B)*(s/(k:Rat))=B*s := by
      have inv := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt kP)
      simp only [Rat.div_def]
      grind
    change _≤((k:Rat)*B)*(s/(k:Rat)) at e
    rw [div] at e
    exact Rat.le_trans e span
  · have eq (x : {a : Fin w // a∈A}) : (val x:Rat)=(k:Rat)*(D.value x-D.mu L) := grid x
    rw [L.average_eq _ _ eq,L.average_scale,D.centered_mean,Rat.mul_zero]
  · have fact (x : {a : Fin w // a∈A}) :
        (val x:Rat)*(val x:Rat)=((k:Rat)*(k:Rat))*((D.value x-D.mu L)*(D.value x-D.mu L)) := by
      have eq : (val x:Rat)=(k:Rat)*(D.value x-D.mu L) := grid x
      rw [eq]
      grind
    rw [L.average_eq _ _ fact,L.average_scale]
    exact Rat.mul_le_mul_of_nonneg_left (D.centered_second L)
      (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)

inductive Score (B : Rat) : {n : Nat}→Run w n→Type where
  | finish : Score B .finish
  | draw {n : Nat} {A : List (Fin w)} {nd : A.Nodup} {L : Law A}
      {next : {a : Fin w // a∈A}→Run w n} (row : ScoreRow A B)
      (rest : ∀ a,Score B (next a)) : Score B (.draw A nd L next)

namespace Score
variable {B : Rat} {R : Run w n}

/-- Raw signed deviation and sum of actual entered conditional means. -/
def observed : ∀ {n : Nat} {R : Run w n},Score B R→List (Fin w)→Rat×Rat
  | _,_,.finish,_ => (0,0)
  | _,_,.draw _ _,[] => (0,0)
  | _,_,.draw (A:=A) (L:=L) row next,x::tr =>
    if good : x∈A then
      let r := observed (next ⟨x,good⟩) tr
      (row.value ⟨x,good⟩-row.mu L+r.1,row.mu L+r.2)
    else (0,0)

def cells : ∀ {n : Nat} {R : Run w n},Score B R→List Rat
  | _,_,.finish => []
  | _,_,.draw (A:=A) (L:=L) row next =>
    A.attach.map (fun x => row.value x-row.mu L)++A.attach.flatMap (fun x => cells (next x))

structure ExactWatch (T : Score B R) (s : Rat) (k : Nat) where
  run : Watch (s/(k:Rat)) R
  center : ∀ tr,R.Reached tr→((run.ledger tr).1:Rat)=(k:Rat)*(T.observed tr).1
  budget : ∀ tr,R.Reached tr→paidVariance (s/(k:Rat)) (run.ledger tr).2=2*s*s*B*(T.observed tr).2

noncomputable def makeWatch (s : Rat) (k : Nat) (k0 : 0<k) (s0 : 0≤s) (B0 : 0≤B)
    (span : B*s≤1/2) : ∀ {n : Nat} {R : Run w n} (T : Score B R),Cleared T.cells k→ExactWatch T s k
  | _,_,.finish,_ => ⟨.finish,fun _ _ => by simp [Watch.ledger,observed,Rat.mul_zero],
      fun _ _ => by simp [Watch.ledger,observed,paidVariance,Rat.mul_zero]⟩
  | _,_,.draw (A:=A) (nd:=nd) (L:=L) row next,clear => by
    have exactJump (x : {a : Fin w // a∈A}) :
        (cut k (row.value x-row.mu L):Rat)=(k:Rat)*(row.value x-row.mu L) :=
      clear _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_attach _ _,rfl⟩))
    let step := row.integer_stage L k k0 s0 B0 span exactJump
    let rest (x : {a : Fin w // a∈A}) := makeWatch s k k0 s0 B0 span (next x) (fun y h =>
      clear y (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,List.mem_attach _ _,h⟩)))
    let installed := Watch.draw (nd:=nd) step (fun x => (rest x).run)
    refine ⟨installed,?_,?_⟩
    · intro tr live
      cases live with
      | @step _ _ _ _ _ a tr arrived =>
        have continuation := (rest a).center tr arrived
        have move : (installed.ledger (a.val::tr)).1=step.jmp a+((rest a).run.ledger tr).1 := by
          simp only [installed,Watch.ledger,dite_eq_left a.property]
        have first : (step.jmp a:Rat)=(k:Rat)*(row.value a-row.mu L) := exactJump a
        rw [move,Rat.intCast_add,first,continuation]
        simp only [observed,dite_eq_left a.property,Rat.mul_add]
    · intro tr live
      cases live with
      | @step _ _ _ _ _ a tr arrived =>
        have continuation := (rest a).budget tr arrived
        have move : (installed.ledger (a.val::tr)).2=(0,step.var)::((rest a).run.ledger tr).2 := by
          simp only [installed,Watch.ledger,dite_eq_left a.property]
        have first : varianceCap (s/(k:Rat)) step.var=2*s*s*B*row.mu L := by
          have inv := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr k0))
          change 2*(s/(k:Rat))*(s/(k:Rat))*((k:Rat)*(k:Rat)*(B*row.mu L))=_
          simp only [Rat.div_def]
          grind
        rw [move]
        change varianceCap (s/(k:Rat)) step.var+paidVariance (s/(k:Rat)) ((rest a).run.ledger tr).2=_
        rw [first,continuation]
        simp only [observed,dite_eq_left a.property,Rat.mul_add]

end Score
end BHPT.SmallCore.BlockEligibility.Weighted
