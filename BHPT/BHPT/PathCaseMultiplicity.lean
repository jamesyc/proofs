module
public import BHPT.CoinTests
public import BHPT.NibblePairCharge

@[expose] public section

/-! Fixed-order factorial moments for the P repeated-endpoint test.
Pairs of prescribed jobs need not be mutually independent. The
caller supplies the genuine joint bound on any fixed distinct IDs.
A fixed moment order avoids arithmetic with a variable factorial. -/

namespace BHPT.PathCase

open Coins Nibble
variable {α : Type} [DecidableEq α]

def distinctTuples (W : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => W.flatMap fun x => (distinctTuples (W.erase x) n).map (x::·)

theorem tuple_length {W : List α} {k : Nat} {X : List α} (h : X∈distinctTuples W k) :
    X.length=k := by
  induction k generalizing W X with
  | zero => have e : X=[] := List.mem_singleton.mp h; simp [e]
  | succ k ih =>
    obtain ⟨a,_,z⟩ := List.mem_flatMap.mp h
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp z
    rw [List.length_cons,ih hY]

theorem tuple_sub {W : List α} {k : Nat} {X : List α} (h : X∈distinctTuples W k) :
    X⊆W := by
  induction k generalizing W X with
  | zero => have e : X=[] := List.mem_singleton.mp h; rw [e]; simp
  | succ k ih =>
    obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp h
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp z
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ha
    · exact List.mem_of_mem_erase (ih hY hy)

theorem tuple_distinct {W : List α} {k : Nat} {X : List α} (nd : W.Nodup)
    (h : X∈distinctTuples W k) : X.Nodup := by
  induction k generalizing W X with
  | zero => have e : X=[] := List.mem_singleton.mp h; simp [e]
  | succ k ih =>
    obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp h
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp z
    exact List.nodup_cons.mpr ⟨fun q => nd.not_mem_erase (tuple_sub hY q),ih (nd.erase _) hY⟩

omit [DecidableEq α] in
private theorem sum_const_le (W : List α) (f : α→Nat) (s : Nat)
    (cap : ∀ x∈W,f x≤s) : (W.map f).sum≤W.length*s := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have e := cap a (by simp)
    have q := ih (fun x hx => cap x (by simp [hx]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
    omega

theorem tuple_count (W : List α) (k : Nat) : (distinctTuples W k).length≤W.length^k := by
  induction k generalizing W with
  | zero => simp [distinctTuples]
  | succ k ih =>
    simp only [distinctTuples,List.length_flatMap,List.length_map,Nat.pow_succ,Nat.mul_comm]
    exact sum_const_le _ _ _ (fun x _ => Nat.le_trans (ih _) (Nat.pow_le_pow_left (List.length_erase_le ..) _))

def hitsOn (f : α→Bool) (W : List α) (k : Nat) : Nat :=
  (distinctTuples W k).countP (fun A => A.all f)

omit [DecidableEq α] in
private theorem sum_lower (W : List α) (f : α → Bool) (h : α→Nat) (z : Nat)
    (small : ∀ a∈W,f a=true → z≤h a) :
    W.countP f*z ≤ (W.map fun x => if f x then h x else 0).sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have w := ih (fun x hx => small x (by simp [hx]))
    by_cases h' : f a
    · have x := small a (by simp) h'
      simp only [List.countP_cons_of_pos h',List.map_cons,List.sum_cons,ite_eq_left h',Nat.add_mul,Nat.one_mul]
      omega
    · simpa only [List.countP_cons_of_neg h',List.map_cons,List.sum_cons,ite_eq_right h',Nat.zero_add] using w

private theorem count_erase (W : List α) (f : α→Bool) (x : α) (hx : x∈W) (yes : f x=true) :
    (W.erase x).countP f + 1 = W.countP f := by
  induction W with
  | nil => cases hx
  | cons a W ih =>
    by_cases e : a=x
    · subst a
      simp [yes]
    · have h : x∈W := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      have q := ih h
      rw [List.erase_cons_tail (fun h => e (beq_iff_eq.mp h))]
      simp only [List.countP_cons]
      omega

/-- If at least d+k requests hit, the ordered k-tuple count of
distinct hitting requests is at least d^k. -/
theorem hit_tuples_lower (W : List α) (f : α→Bool) (k d : Nat)
    (nd : W.Nodup) (hits : d+k≤W.countP f) : d^k≤hitsOn f W k := by
  induction k generalizing W with
  | zero => simp [hitsOn,distinctTuples]
  | succ k ih =>
    unfold hitsOn
    rw [distinctTuples,List.countP_flatMap]
    have e (a : α) (_ : a∈W) :
        ((distinctTuples (W.erase a) k).map (a::·)).countP (fun A => A.all f) =
          if f a then hitsOn f (W.erase a) k else 0 := by
      rw [List.countP_map]
      cases h : f a <;> simp [hitsOn,Function.comp_def,h]
    simp only [Function.comp_def]
    rw [List.map_congr_left e]
    have l := sum_lower W f (fun a => hitsOn f (W.erase a) k) (d^k) (fun a ha fa =>
      ih (W.erase a) (nd.erase _) (by have q := count_erase W f a ha fa; omega))
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) l

/-- The observed number of hitting distinct tuples has bounded raw
expectation if every literal distinct collection has its joint bound.
No conditioning on eventual success appears. -/
theorem hit_tuples_expectation {β : Type} [DecidableEq β] (L : List β) (p : β→Rat)
    (W : List α) (nd : W.Nodup) (k : Nat) (q : Rat) (q0 : 0≤q)
    (f : (β→Bool) → α → Bool)
    (joint : ∀ X, X.Nodup → X⊆W → X.length=k →
      expectation p L (fun ω => indicator (X.all (f ω))) ≤ q^k) :
    expectation p L (fun ω => (hitsOn (f ω) W k:Rat)) ≤ (W.length:Rat)^k*q^k := by
  let X := distinctTuples W k
  have cast_card (M : List (List α)) (u : α→Bool) :
      (M.countP (fun A => A.all u):Rat) = (M.map fun A => indicator (A.all u)).sum := by
    induction M with
    | nil => rfl
    | cons a M ih =>
      simp only [List.countP_cons,Rat.natCast_add,List.map_cons,List.sum_cons,ih,indicator]
      cases a.all u <;> simp [Rat.zero_add,Rat.add_comm]
  have E : (fun ω => (hitsOn (f ω) W k:Rat)) =
      fun ω => (X.map (fun A => indicator (A.all (f ω)))).sum :=
    funext (fun ω => cast_card X (f ω))
  rw [E,expectation_sum]
  have h := rat_sum_map_le X (fun A => expectation p L (fun ω => indicator (A.all (f ω))))
    (fun _ => q^k) (fun A ha => joint A (tuple_distinct nd ha) (tuple_sub ha) (tuple_length ha))
  rw [rat_sum_const] at h
  refine Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.pow_nonneg q0))
  rw [←Rat.natCast_pow]
  exact Rat.natCast_le_natCast.mpr (tuple_count W k)

/-- Unconditional high-multiplicity tail on the actual finite tape.
The factor `d^k` comes from distinct hits, not from counting relaxed
proposals that later failed. -/
theorem repeated_tail {β : Type} [DecidableEq β] (L : List β) (p : β→Rat)
    (W : List α) (nd : W.Nodup) (k d : Nat) (q : Rat) (q0 : 0≤q)
    (f : (β→Bool) → α → Bool) (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (joint : ∀ X, X.Nodup → X⊆W → X.length=k →
      expectation p L (fun ω => indicator (X.all (f ω))) ≤ q^k) :
    (d:Rat)^k * expectation p L (fun ω => indicator (decide (d+k≤W.countP (f ω)))) ≤
      (W.length:Rat)^k*q^k := by
  rw [←exp_scale]
  refine Rat.le_trans (exp_mono p L law _ _ (fun ω => ?_))
    (hit_tuples_expectation L p W nd k q q0 f joint)
  by_cases h : d+k≤W.countP (f ω)
  · have e := Rat.natCast_le_natCast.mpr (hit_tuples_lower W (f ω) k d nd h)
    simpa only [indicator,decide_eq_true h,ite_true,Rat.mul_one,Rat.natCast_pow] using e
  · simp only [indicator,decide_eq_false h,Bool.false_eq_true,ite_false,Rat.mul_zero]
    exact Rat.natCast_nonneg

end BHPT.PathCase
