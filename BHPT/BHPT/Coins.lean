module
public import Std
public import Init.Grind.Ordered.Rat

@[expose] public section

/-! Finite independent rational Bernoulli laws. All denominators are part
of the input, not hidden assertions about real-valued sampling. -/
namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

def put (ω : α → Bool) (a : α) (b : Bool) : α → Bool :=
  fun x => if x=a then b else ω x

@[simp] theorem put_same (ω : α → Bool) (a : α) (b : Bool) :
    put ω a b a=b := by simp [put]

theorem put_other {ω : α → Bool} {a x : α} (b : Bool) (h : x≠a) :
    put ω a b x=ω x := by simp [put,h]

def expectation (p : α → Rat) : List α → ((α → Bool) → Rat) → Rat
  | [], f => f (fun _ => false)
  | a::L, f =>
      (1-p a)*expectation p L (fun ω => f (put ω a false)) +
        p a*expectation p L (fun ω => f (put ω a true))

theorem complement_sum (p : Rat) : 1-p+p=1 :=
  Rat.sub_add_cancel

theorem exp_const (p : α → Rat) (L : List α) (c : Rat) :
    expectation p L (fun _ => c)=c := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [expectation,ih,← Rat.add_mul,complement_sum,Rat.one_mul]

theorem exp_add (p : α → Rat) (L : List α) (f g : (α → Bool) → Rat) :
    expectation p L (fun ω => f ω+g ω)=expectation p L f+expectation p L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons a L ih =>
    simp only [expectation,ih,Rat.mul_add]
    ac_rfl

theorem exp_scale (p : α → Rat) (L : List α) (f : (α → Bool) → Rat) (c : Rat) :
    expectation p L (fun ω => c*f ω)=c*expectation p L f := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    simp only [expectation,ih,Rat.mul_add]
    grind

theorem rat_add_le {a b c d : Rat} (h : a≤b) (k : c≤d) : a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

theorem exp_mono (p : α → Rat) (L : List α) (nonneg : ∀ a∈L, 0 ≤ p a ∧ p a≤1)
    (f g : (α → Bool) → Rat) (h : ∀ ω, f ω≤g ω) :
    expectation p L f ≤ expectation p L g := by
  induction L generalizing f g with
  | nil => exact h _
  | cons a L ih =>
    have hp := nonneg a (by simp)
    have hq : 0≤1-p a := (Rat.le_iff_sub_nonneg _ _).mp hp.2
    have rest : ∀ x∈L, 0≤p x ∧ p x≤1 := fun x hx => nonneg x (by simp [hx])
    apply rat_add_le
    · exact Rat.mul_le_mul_of_nonneg_left (ih rest _ _ (fun ω => h (put ω a false))) hq
    · exact Rat.mul_le_mul_of_nonneg_left (ih rest _ _ (fun ω => h (put ω a true))) hp.1

def validBit (need : Option Bool) (b : Bool) : Bool :=
  match need with | none => true | some q => q == b

def conforms (need : α → Option Bool) (L : List α) (ω : α → Bool) : Bool :=
  L.all (fun x => validBit (need x) (ω x))

theorem conforms_other (need : α → Option Bool) (L : List α) {a : α}
    (outside : a∉L) (ω : α → Bool) (b : Bool) :
    conforms need L (put ω a b)=conforms need L ω := by
  unfold conforms
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h x hx
  · have nx : x≠a := fun e => outside (by rwa [e] at hx)
    have hx' := h x hx
    rwa [put_other b nx] at hx'
  · have nx : x≠a := fun e => outside (by rwa [e] at hx)
    rw [put_other b nx]
    exact h x hx

def prescribedWeight (prob : Rat) : Option Bool → Rat
  | none => 1
  | some false => 1-prob
  | some true => prob

def prescription (p : α → Rat) (need : α → Option Bool) (L : List α) : Rat :=
  (L.map fun a => prescribedWeight (p a) (need a)).prod

def indicator (b : Bool) : Rat := if b then 1 else 0

/-- Product probability for an arbitrary set of distinct typed addresses,
with unused entries integrated out, not treated as extra conditions. -/
theorem product_event (p : α → Rat) (L : List α) (nd : L.Nodup)
    (need : α → Option Bool) :
    expectation p L (fun ω => indicator (conforms need L ω)) = prescription p need L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have tail := (List.nodup_cons.mp nd).2
    have escape := (List.nodup_cons.mp nd).1
    have left (b : Bool) :
        (fun ω => indicator (conforms need (a::L) (put ω a b))) =
        (fun ω => if validBit (need a) b then indicator (conforms need L ω) else 0) := by
      funext ω
      unfold conforms at *
      simp only [List.all_cons,put_same]
      have h := conforms_other need L escape ω b
      unfold conforms at h
      rw [h]
      cases validBit (need a) b <;> simp [indicator]
    simp only [expectation,left,prescription,List.map_cons,List.prod_cons]
    have h := ih tail
    cases q : need a with
    | none =>
      simp [validBit,prescribedWeight,h,prescription,← Rat.add_mul,complement_sum]
    | some b =>
      cases b <;> simp [validBit,prescribedWeight,h,prescription,exp_const,Rat.add_zero,Rat.zero_add]

theorem exp_indicator_nonneg (p : α → Rat) (L : List α)
    (nonneg : ∀ a∈L, 0 ≤ p a ∧ p a≤1) (event : (α→Bool) → Bool) :
    0 ≤ expectation p L (fun ω => indicator (event ω)) := by
  rw [← exp_const p L 0]
  exact exp_mono p L nonneg _ _ (fun ω => by cases event ω <;> decide)

theorem expectation_sum (p : α→Rat) (L : List α) (terms : List β) (f : β→(α→Bool)→Rat) :
    expectation p L (fun ω => (terms.map fun b => f b ω).sum) =
      (terms.map fun b => expectation p L (f b)).sum := by
  induction terms with
  | nil => exact exp_const p L 0
  | cons t terms ih => simp only [List.map_cons,List.sum_cons,exp_add,ih]

end BHPT.Coins
