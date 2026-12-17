module
public import BHPT.Martingale

@[expose] public section

namespace BHPT.Coins

open Martingale
variable {α : Type} [DecidableEq α]

theorem put_comm (ω : α→Bool) {a b : α} (hne : a≠b) (u v : Bool) :
    put (put ω a u) b v = put (put ω b v) a u := by
  funext x
  unfold put
  by_cases hx : x=a <;> by_cases hy : x=b
  · exact False.elim (hne (hx.symm.trans hy))
  · subst x; simp [hne]
  · subst x; simp [Ne.symm hne]
  · simp [hx,hy]

/-- One-coordinate changes of at most the stated score width. -/
def HasWidth (f : (α→Bool)→Rat) (a : α) (c : Rat) : Prop :=
  ∀ ω, f (put ω a true) ≤ f (put ω a false)+c ∧
    f (put ω a false) ≤ f (put ω a true)+c

theorem width_restrict {a b : α} (ne : a≠b) {c : Rat} {f : (α→Bool)→Rat}
    (h : HasWidth f a c) (v : Bool) : HasWidth (fun ω => f (put ω b v)) a c := by
  intro ω
  simp only [put_comm ω ne _ v]
  exact h (put ω b v)

theorem branch_width (p : α→Rat) (L : List α) (good : ∀ a∈L, 0≤p a ∧ p a≤1)
    (f : (α→Bool)→Rat) (a : α) (c : Rat) (h : HasWidth f a c) :
    expectation p L (fun ω => f (put ω a true)) ≤ expectation p L (fun ω => f (put ω a false))+c ∧
    expectation p L (fun ω => f (put ω a false)) ≤ expectation p L (fun ω => f (put ω a true))+c := by
  constructor
  · have e := exp_mono p L good (fun ω => f (put ω a true))
        (fun ω => f (put ω a false)+c) (fun ω => (h ω).1)
    rwa [exp_add,exp_const] at e
  · have e := exp_mono p L good (fun ω => f (put ω a false))
        (fun ω => f (put ω a true)+c) (fun ω => (h ω).2)
    rwa [exp_add,exp_const] at e

def allMeans (p : α→Rat) : List α → ((α→Bool)→Rat) → List Rat
  | [], f => [expectation p [] f]
  | a::L, f => expectation p (a::L) f ::
    (allMeans p L (fun ω => f (put ω a false))++allMeans p L (fun ω => f (put ω a true)))

theorem mean_in_means (p : α→Rat) (L : List α) (f : (α→Bool)→Rat) :
    expectation p L f∈allMeans p L f := by
  cases L <;> simp [allMeans]

def Cleared (L : List Rat) (k : Nat) : Prop :=
  ∀ x∈L, ((((k:Rat)*x).floor : Int):Rat)=(k:Rat)*x

theorem mul_den_eq_num (x : Rat) : (x.den:Rat)*x = (x.num:Rat) := by
  have r : x=(x.num:Rat)/(x.den:Rat) := by
    rw [← Rat.mkRat_eq_div,Rat.mkRat_self]
  calc
    (x.den:Rat)*x = (x.den:Rat)*((x.num:Rat)/(x.den:Rat)) := congrArg ((x.den:Rat)*·) r
    _ = (x.num:Rat) := by rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr x.den_pos))]

theorem denom_cleared {x : Rat} {k : Nat} (h : x.den∣k) :
    ((((k:Rat)*x).floor : Int):Rat)=(k:Rat)*x := by
  obtain ⟨q,rfl⟩ := h
  have e : ((x.den*q:Nat):Rat)*x = ((q:Int)*x.num : Int) := by
    rw [Rat.natCast_mul,Rat.mul_comm (x.den:Rat),Rat.mul_assoc,mul_den_eq_num,Rat.intCast_mul,Rat.intCast_natCast]
  rw [e,Rat.floor_intCast]

theorem finite_clear (L : List Rat) : ∃ k : Nat, 0<k ∧ Cleared L k := by
  let k := (L.map Rat.den).prod
  have hp (M : List Rat) : 0<(M.map Rat.den).prod := by
    induction M with
    | nil => decide
    | cons x M ih => exact Nat.mul_pos x.den_pos ih
  have hd (M : List Rat) : ∀ x∈M, x.den∣(M.map Rat.den).prod := by
    induction M with
    | nil => simp
    | cons t M ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.dvd_mul_right x.den _
      · exact Nat.dvd_trans (ih x hx) (Nat.dvd_mul_left _ t.den)
  exact ⟨k,hp L,fun x hx => denom_cleared (hd L x hx)⟩

def cut (k : Nat) (x : Rat) : Int := ((k:Rat)*x).floor

def reveal (p : α→Rat) (k : Nat) : List α → ((α→Bool)→Rat) → Experiment
  | [], _ => .stop
  | a::L, f =>
    let f₀ := fun ω => f (put ω a false)
    let f₁ := fun ω => f (put ω a true)
    let m := cut k (expectation p (a::L) f)
    .flip (p a) (cut k (expectation p L f₀)-m) (cut k (expectation p L f₁)-m)
      (reveal p k L f₀) (reveal p k L f₁)

theorem reveal_mean (p : α→Rat) (k : Nat) (L : List α) (f : (α→Bool)→Rat)
    (g : Int→Rat) :
    (reveal p k L f).mean g =
      expectation p L (fun ω => g (cut k (f ω)-cut k (expectation p L f))) := by
  induction L generalizing f g with
  | nil =>
    change g 0 = g (cut k (f (fun _ => false))-cut k (f (fun _ => false)))
    rw [Int.sub_self]
  | cons a L ih =>
    unfold reveal Experiment.mean
    rw [ih,ih]
    have tel (a b c : Int) : a-b+(c-a)=c-b := by omega
    simp only [tel]
    rfl

end BHPT.Coins
