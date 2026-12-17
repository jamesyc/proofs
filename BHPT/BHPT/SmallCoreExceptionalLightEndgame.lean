module
public import BHPT.SmallCoreExceptionalLightMarket

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted ExceptionalSelected.Light

variable {t w : Nat}

/-- Undo the confidence test's common normalization, on the identical
checked event trace and its exact entered mean. -/
private theorem uncertainty_in_units {m : Nat} (m0 : 0<m) (B : Rat) (raw : LightMark t w→Nat)
    (events : List (Option (LightMark t w))) (μ : Rat) (sign : Bool)
    (fit : ∀ e∈events,∀ v,e=some v→charge m (raw v)≤B)
    (ok : (if sign then μ-rowMass events (readLight m B raw)
      else rowMass events (readLight m B raw)-μ)<lightError) :
    let a := (mass (events.filterMap id) raw:Rat)
    let b := μ*(11000*(m:Rat))
    (if sign then b-a else a-b)<(m:Rat) := by
  let f := (11000:Rat)*(m:Rat)
  have f0 : 0<f := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr m0)
  let a := (mass (events.filterMap id) raw:Rat)
  have err : lightError*f=(m:Rat) := by
    unfold lightError f
    rw [←Rat.mul_assoc,Rat.div_mul_cancel (by decide : (11000:Rat)≠0),Rat.one_mul]
  rw [read_light_exact m B raw events fit] at ok
  change (if sign then μ-a/f else a/f-μ)<lightError at ok
  change (if sign then μ*f-a else a-μ*f)<(m:Rat)
  cases sign
  · simp only [Bool.false_eq_true,ite_false] at ok ⊢
    have h := (Rat.mul_lt_mul_right f0).mpr ok
    rw [err,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.div_mul_cancel (Rat.ne_of_gt f0),
      ←Rat.sub_eq_add_neg] at h
    exact h
  · simp only [ite_true] at ok ⊢
    have h := (Rat.mul_lt_mul_right f0).mpr ok
    rw [err,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.div_mul_cancel (Rat.ne_of_gt f0),
      ←Rat.sub_eq_add_neg] at h
    exact h

variable {m t g : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))
variable (Q W : List (Fin (m+1+p))) (s r : Nat)
variable (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
variable (offer : ∀ i I (S : Z.LightWorld (t:=t)),valid (i::I) S→¬S.alert Z Q (10200*s)→
  ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W [] wBan,
    ∀ B : C.Payment,valid I (S.advance Z jobs i B))

/-- Exact chronological experiment from the one physical heavy
receipt. A safe chosen trace is an actual completion of all light
dates rather than just accurate measurements on an early halt. -/
theorem finish_measured_light (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    {B : Rat} (B0 : 0≤B) (jump : B≤1/(11000*(r:Rat)))
    (physicalSize : Q.length=s) (big : ((10:Nat)^55)^100≤s) (hi : s<(r+1)^100)
    (μH μL : Rat) (sumLo : 10000*(s:Rat)≤μH+μL) (sumHi : μH+μL≤10009*(s:Rat))
    (heavyLo : ∀ x∈Q,μH-10*(s:Rat)≤(S.oldLoad x:Rat))
    (heavyHi : ∀ x∈Q,(S.oldLoad x:Rat)≤μH+22*(s:Rat))
    (empty : S.paidMarks=[]) :
    let T := Z.light_program jobs Q W (10200*s) valid offer I S ready
    ( ∀ x∈Q,∀ tr,T.run.Reached tr→
      ((T.score (lightTest s B B0 (LightMark.single x) false).val
        (lightTest s B B0 (LightMark.single x) false).box).observed tr).2*(11000*(s:Rat))≤μL+12*(s:Rat)) →
    ( ∀ x∈Q,∀ tr events (A : Z.LightOutcome jobs Q W (10200*s) valid I S),
      T.run.Reached tr→T.read tr=some (events,A)→A.done=I→
      μL-2*(s:Rat)≤((T.score (lightTest s B B0 (LightMark.single x) true).val
        (lightTest s B B0 (LightMark.single x) true).box).observed tr).2*(11000*(s:Rat))) →
    ( ∀ x∈Q,∀ y∈Q,y≠x→∀ tr,T.run.Reached tr→
      ((T.score (lightTest s B B0 (LightMark.pair x y) false).val
        (lightTest s B B0 (LightMark.pair x y) false).box).observed tr).2*(11000*(s:Rat))≤(s:Rat)) →
    ( ∀ e∈light_queries Q s B B0,∀ tr,T.run.Reached tr→((T.score e.val e.box).observed tr).2≤2) →
    ( ∀ x∈Q,∀ tr ev A,T.run.Reached tr→T.read tr=some (ev,A)→
      ∀ e∈ev,∀ a,e=some a→charge s (LightMark.single x a)≤B) →
    ( ∀ x∈Q,∀ y∈Q,y≠x→∀ tr ev A,T.run.Reached tr→T.read tr=some (ev,A)→
      ∀ e∈ev,∀ a,e=some a→charge s (LightMark.pair x y a)≤B) →
    ∃ A : Z.LightOutcome jobs Q W (10200*s) valid I S,A.done=I ∧
      (∀ x∈Q,9800*s≤A.last.load Z x ∧ A.last.load Z x≤10200*s) ∧
      (∀ x∈Q,∀ y∈Q,y≠x→mass A.last.paidMarks (LightMark.pair x y)≤2*s) := by
  intro T analyzeUpper analyzeLower analyzePair means fitLoad fitPair
  obtain ⟨tr,ev,A,reached,read,watch⟩ := T.choose_priced B0 (light_queries Q s B B0) s r big hi jump means
    (light_queries_length Q s B B0 physicalSize)
  have exact := Z.light_program_reads jobs Q W (10200*s) valid offer I S ready tr ev A read
  have marksEq : A.last.paidMarks=ev.filterMap id := by simpa only [empty,List.nil_append] using exact.2
  have s0 : 0<s := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos (by decide))) big
  have rawLoad (x : Fin (m+1+p)) :
      A.last.load Z x=S.oldLoad x+mass (ev.filterMap id) (LightMark.single x) := by
    unfold LightWorld.load
    rw [exact.1,marksEq]
  have upper (x) (hx : x∈Q) : A.last.load Z x≤10200*s := by
    let e := lightTest (t:=t) s B B0 (LightMark.single x) false
    let μ := ((T.score e.val e.box).observed tr).2
    have h := watch e (light_load_enrolled Q s B B0 x hx false)
    change rowMass ev (readLight s B (LightMark.single x))-μ<lightError at h
    have u := uncertainty_in_units s0 B (LightMark.single x) ev μ false
      (fitLoad x hx tr ev A reached read) h
    change (mass (ev.filterMap id) (LightMark.single x):Rat)-μ*(11000*(s:Rat)) < (s:Rat) at u
    have b := analyzeUpper x hx tr reached
    change μ*(11000*(s:Rat))≤μL+12*(s:Rat) at b
    have c := heavyHi x hx
    rw [rawLoad]
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  have full := A.all_if_safe Z jobs upper
  refine ⟨A,full,?_,?_⟩
  · intro x hx
    let e := lightTest (t:=t) s B B0 (LightMark.single x) true
    let μ := ((T.score e.val e.box).observed tr).2
    have h := watch e (light_load_enrolled Q s B B0 x hx true)
    change μ-rowMass ev (readLight s B (LightMark.single x))<lightError at h
    have u := uncertainty_in_units s0 B (LightMark.single x) ev μ true
      (fitLoad x hx tr ev A reached read) h
    change μ*(11000*(s:Rat))-(mass (ev.filterMap id) (LightMark.single x):Rat) < (s:Rat) at u
    have b := analyzeLower x hx tr ev A reached read full
    change μL-2*(s:Rat)≤μ*(11000*(s:Rat)) at b
    have c := heavyLo x hx
    refine ⟨?_,upper x hx⟩
    rw [rawLoad]
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · intro x hx y hy apart
    let e := lightTest (t:=t) s B B0 (LightMark.pair x y) false
    let μ := ((T.score e.val e.box).observed tr).2
    have h := watch e (light_pair_enrolled Q s B B0 x y hx hy apart)
    change rowMass ev (readLight s B (LightMark.pair x y))-μ<lightError at h
    have u := uncertainty_in_units s0 B (LightMark.pair x y) ev μ false
      (fitPair x hx y hy apart tr ev A reached read) h
    change (mass (ev.filterMap id) (LightMark.pair x y):Rat)-μ*(11000*(s:Rat)) < (s:Rat) at u
    have b := analyzePair x hx y hy apart tr reached
    change μ*(11000*(s:Rat))≤(s:Rat) at b
    rw [marksEq]
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    grind

end BHPT.SmallCore.Regular.Layout
