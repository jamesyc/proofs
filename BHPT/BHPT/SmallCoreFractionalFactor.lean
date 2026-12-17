module
public import BHPT.SmallCoreLayers

@[expose] public section

/-! A common-denominator fractional factor certifies the exact integral
cut inequalities on the same bipartite edge copies. -/
namespace BHPT.SmallCore

private theorem point_mass [DecidableEq β] (X : List β) (nd : X.Nodup) (x : β) (w : Nat) :
    mass X (fun y => if x=y then w else 0) = if x∈X then w else 0 := by
  induction X with
  | nil => simp [mass]
  | cons y X ih =>
    have hh := List.nodup_cons.mp nd
    change (if x=y then w else 0)+mass X (fun y => if x=y then w else 0) =
      (if x∈y::X then w else 0)
    rw [ih hh.2]
    by_cases eq : x=y
    · subst y
      simp [hh.1]
    · simp [eq]

/-- Weighted fiber counting preserves every physical identifier,
including parallel edges or repeated endpoint classes. -/
theorem mass_weighted_bucket [DecidableEq β] (X : List β) (nd : X.Nodup)
    (E : List α) (key : α→β) (w : α→Nat) :
    mass X (fun x => mass (bucket E key x) w) =
      mass (E.filter (fun a => decide (key a∈X))) w := by
  induction E with
  | nil =>
    change mass X (fun _ => 0)=0
    rw [mass_const,Nat.zero_mul]
  | cons a E ih =>
    have step : (fun x => mass (bucket (a::E) key x) w) =
        (fun x => (if key a=x then w a else 0)+mass (bucket E key x) w) := by
      funext x
      by_cases eq : key a=x <;> simp [bucket,mass,eq]
    rw [step,mass_add,point_mass X nd,ih]
    by_cases h : key a∈X <;> simp [mass,h]

namespace BipartiteCopies

variable {l r p : Nat} (G : BipartiteCopies l r p)

def weightedLeft (w : Fin p→Nat) (a : Fin l) : Nat :=
  mass (bucket (List.finRange p) G.left a) w

def weightedRight (w : Fin p→Nat) (b : Fin r) : Nat :=
  mass (bucket (List.finRange p) G.right b) w

theorem weighted_left_query (w : Fin p→Nat) (X : List (Fin l)) (nd : X.Nodup) :
    mass X (G.weightedLeft w) =
      mass (List.finRange p) (fun e => if G.left e∈X then w e else 0) := by
  rw [show mass X (G.weightedLeft w) =
      mass ((List.finRange p).filter (fun e => decide (G.left e∈X))) w from
    mass_weighted_bucket X nd _ G.left w]
  simpa only [mass,decide_eq_true_eq] using
    (DegreeLedger.sum_filter_as_weight (List.finRange p) (fun e => decide (G.left e∈X)) w)

theorem weighted_right_query (w : Fin p→Nat) (Y : List (Fin r)) (nd : Y.Nodup) :
    mass Y (G.weightedRight w) =
      mass (List.finRange p) (fun e => if G.right e∈Y then w e else 0) := by
  rw [show mass Y (G.weightedRight w) =
      mass ((List.finRange p).filter (fun e => decide (G.right e∈Y))) w from
    mass_weighted_bucket Y nd _ G.right w]
  simpa only [mass,decide_eq_true_eq] using
    (DegreeLedger.sum_filter_as_weight (List.finRange p) (fun e => decide (G.right e∈Y)) w)

/-- The actual crossing copies have enough capacity for every
left-minus-right weighted deficit. -/
theorem weighted_cut (w : Fin p→Nat) (scale : Nat) (cap : ∀ e,w e≤scale)
    (X : List (Fin l)) (Y : List (Fin r)) (xn : X.Nodup) (yn : Y.Nodup) :
    mass X (G.weightedLeft w)≤scale*(G.crossing X Y).length+mass Y (G.weightedRight w) := by
  rw [weighted_left_query G w X xn,weighted_right_query G w Y yn]
  let L := List.finRange p
  let left e := if G.left e∈X then w e else 0
  let right e := if G.right e∈Y then w e else 0
  let cross e := if G.left e∈X ∧ G.right e∉Y then scale else 0
  have pay (e : Fin p) (_ : e∈L) : left e≤cross e+right e := by
    by_cases a : G.left e∈X <;> by_cases b : G.right e∈Y <;> simp [left,right,cross,a,b,cap e]
  have ledger := DegreeLedger.sum_map_le L left (fun e => cross e+right e) pay
  have h : mass L left≤mass L (fun e => cross e+right e) := ledger
  rw [mass_add] at h
  have c : mass L cross=scale*(G.crossing X Y).length := by
    unfold cross crossing mass L
    have h := DegreeLedger.sum_filter_as_weight (List.finRange p)
      (fun e => decide (G.left e∈X ∧ G.right e∉Y)) (fun _ => scale)
    simp only [decide_eq_true_eq] at h
    rw [←h,DegreeLedger.sum_map_const]
  rw [c] at h
  exact h

/-- Arithmetic certificate for an exact integral bipartite factor.
The input weights are nonnegative numerator counts; every physical
copy has capacity scale. No real-number or optimization oracle occurs. -/
theorem fraction_to_factor (w : Fin p→Nat) (scale : Nat) (scalePos : 0<scale)
    (cap : ∀ e,w e≤scale) (A : Fin l→Nat) (B : Fin r→Nat)
    (left : ∀ a,G.weightedLeft w a=scale*A a)
    (right : ∀ b,G.weightedRight w b=scale*B b) :
    Nonempty (G.Factor A B) := by
  have ml (X : List (Fin l)) : mass X (G.weightedLeft w)=scale*mass X A := by
    rw [←mass_scale]
    exact congrArg (mass X) (funext left)
  have mr (Y : List (Fin r)) : mass Y (G.weightedRight w)=scale*mass Y B := by
    rw [←mass_scale]
    exact congrArg (mass Y) (funext right)
  have wholeL := weighted_left_query G w (List.finRange l) (List.nodup_finRange _)
  have wholeR := weighted_right_query G w (List.finRange r) (List.nodup_finRange _)
  simp only [List.mem_finRange,ite_true] at wholeL wholeR
  rw [ml] at wholeL
  rw [mr] at wholeR
  apply G.exact_factor A B (Nat.eq_of_mul_eq_mul_left scalePos (wholeL.trans wholeR.symm))
  intro X Y xn yn
  have inequality := G.weighted_cut w scale cap X Y xn yn
  rw [ml,mr,←Nat.mul_add] at inequality
  exact Nat.le_of_mul_le_mul_left inequality scalePos

end BipartiteCopies
end BHPT.SmallCore
