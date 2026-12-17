module
public import BHPT.PathChestPressureSum

@[expose] public section

/-! Stage E pointwise pricing reduces to (1) the old-endpoint count,
(2) the ordered masked interior count and (3) a **signed** discrepancy
between observed and expected extra anchor adjacencies.
All counts are evaluated before any new path is selected. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit

variable {v g : Nat} {H : Graph v} (J : Piece H g 6)
variable {w d l h : Rat}

def maskPair (i : Fin 7) (x y : Fin v) : Prop :=
  x∈J.pool i.castSucc ∧ y∈J.pool i.succ

open Classical in
noncomputable def tally (p : Prop) : Rat := if p then 1 else 0

def outsideE (i : Fin 7) := i.val=0 ∨ i.val=6
def nearE (i : Fin 7) := i.val=1 ∨ i.val=5

noncomputable def pinEntry (i : Fin 7) (x y : Fin v) :=
  tally (outsideE i ∧ maskPair J i x y)

noncomputable def coreEntry (i : Fin 7) (x y : Fin v) :=
  tally (¬outsideE i ∧ maskPair J i x y)

noncomputable def neighborEntry (d : Rat) (i : Fin 7) (x y : Fin v) :=
  tally (nearE i ∧ edgeAllowed J i x y) - d*tally (nearE i ∧ maskPair J i x y)

theorem lock_d_cancel (w0 : 0<w) (d0 : 0<d) (h0 : 0<h) (l : Rat) :
    lockPrice w d l h 2 2*d=lockPrice w d l h 2 1 := by
  have y0 : 0<h^6*(w^2*d^1) := Rat.mul_pos (Rat.pow_pos h0) (Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0))
  have t : 0<h^6*(w^2*d^2) := Rat.mul_pos (Rat.pow_pos h0) (Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0))
  have id (b : Rat) (e : 0<b) {a c : Rat} (r : a*b=c*b) : a=c :=
    Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [r]; exact Rat.le_refl) e)
      (Rat.le_of_mul_le_mul_right (by rw [r]; exact Rat.le_refl) e)
  apply id _ y0
  unfold lockPrice
  rw [Rat.mul_assoc,show d*(h^6*(w^2*d^1))=h^6*(w^2*d^2) by
      rw [Rat.pow_succ d 1,Rat.mul_comm d,Rat.mul_assoc,Rat.mul_assoc],
    Rat.div_mul_cancel (Rat.ne_of_gt t),Rat.div_mul_cancel (Rat.ne_of_gt y0)]

theorem one_directed_quote (w0 : 0<w) (d0 : 0<d) (h0 : 0<h) (l : Rat)
    (i : Fin 7) (x y : Fin v) :
    directedQuote J w d l h i x y =
      lockPrice w d l h 1 1 * pinEntry J i x y +
      lockPrice w d l h 2 1 * coreEntry J i x y +
      lockPrice w d l h 2 2 * neighborEntry J d i x y := by
  have dis : nearE i → ¬outsideE i := by unfold nearE outsideE; omega
  unfold directedQuote pinEntry coreEntry neighborEntry tally
  by_cases p : nearE i
  · have k := lock_d_cancel w0 d0 h0 l
    have a : edgeArity i=2 := ite_eq_right (dis p)
    have b : edgeRank i=2 := ite_eq_left p
    simp only [dis p,p,a,b,true_and,false_and,not_false_eq_true,ite_false,
      Rat.mul_zero,Rat.zero_add]
    split <;> split <;> grind only
  · have eq : edgeAllowed J i x y ↔ maskPair J i x y := by
      unfold nearE at p
      unfold edgeAllowed maskPair
      exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,fun r => False.elim (p (.inl r)),
        fun r => False.elim (p (.inr r))⟩⟩
    have b : edgeRank i=1 := ite_eq_right p
    by_cases f : outsideE i
    · have a : edgeArity i=1 := ite_eq_left f
      simp only [eq,p,f,a,b,not_true_eq_false,false_and,true_and,ite_false,
        Rat.mul_zero,Rat.add_zero]
      split <;> grind only
    · have a : edgeArity i=2 := ite_eq_right f
      simp only [eq,p,f,a,b,not_false_eq_true,false_and,true_and,ite_false,
        Rat.mul_zero,Rat.zero_add]
      split <;> grind only

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

abbrev RoleEval (G : Graph v) (g : Nat) := Piece G g 6 → Fin 7 → Fin v → Fin v → Rat

def bothAt (f : RoleEval H g) (i : Fin 7) (e : Edge v) :=
  f J i e.low e.high + f J i e.high e.low

def countRoles (e : Edge (hostOrder b)) (f : RoleEval G m) : Rat :=
  ((List.finRange t).map fun a =>
    ((List.finRange 7).map fun i => bothAt (E.roster.job a) f i e).sum).sum

noncomputable def pinTotal (e : Edge (hostOrder b)) := countRoles E e pinEntry
noncomputable def coreTotal (e : Edge (hostOrder b)) := countRoles E e coreEntry
noncomputable def neighborDrift (d : Rat) (e : Edge (hostOrder b)) :=
  countRoles E e (fun J => neighborEntry J d)

def weightedTriple (A B C x y z : Rat) := A*x+B*y+C*z

private theorem triple_sum {α : Type} (L : List α) (a b c : Rat) (x y z : α → Rat) :
    (L.map (fun i => weightedTriple a b c (x i) (y i) (z i))).sum =
      weightedTriple a b c (L.map x).sum (L.map y).sum (L.map z).sum := by
  unfold weightedTriple
  rw [rat_sum_map_add,rat_sum_map_add,rat_sum_map_scale,rat_sum_map_scale,rat_sum_map_scale]

def pricedCounts (w d l h x y z : Rat) :=
  weightedTriple (lockPrice w d l h 1 1) (lockPrice w d l h 2 1) (lockPrice w d l h 2 2) x y z

/-- All five interior edges have the same main price. Only the two
end-near interior edges enter the signed discrepancy. -/
theorem bill_from_counts (w0 : 0<w) (d0 : 0<d) (h0 : 0<h) (l : Rat)
    (e : Edge (hostOrder b)) :
    roleBill E w d l h e =
      pricedCounts w d l h (pinTotal E e) (coreTotal E e) (neighborDrift E d e) := by
  unfold pricedCounts pinTotal coreTotal neighborDrift countRoles roleBill
  rw [←triple_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←triple_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  suffices ∀ J : Piece G m 6, directedQuote J w d l h i e.low e.high +
      directedQuote J w d l h i e.high e.low =
       weightedTriple (lockPrice w d l h 1 1) (lockPrice w d l h 2 1) (lockPrice w d l h 2 2)
         (bothAt J pinEntry i e) (bothAt J coreEntry i e)
         (bothAt J (fun j => neighborEntry j d) i e) from this (E.roster.job a)
  intro J
  rw [one_directed_quote J w0 d0 h0,one_directed_quote J w0 d0 h0]
  unfold bothAt weightedTriple
  grind only

theorem price_on_counts (w0 : 0<w) (d0 : 0<d) (l0 : 0<l) (h0 : 0<h)
    (bands : ∀ a,PoolWindow (E.roster.job a) w d l h)
    (e : Edge (hostOrder b)) (he : e∈G.edges) :
    pricedCounts w d l h (pinTotal E e) (coreTotal E e) (neighborDrift E d e) ≤ realLoad E e ∧
    realLoad E e ≤ pricedCounts w d h l (pinTotal E e) (coreTotal E e) (neighborDrift E d e) := by
  rw [←bill_from_counts E w0 d0 h0,←bill_from_counts E w0 d0 l0]
  exact real_load_band E bands e he

end BHPT.PathCase.StageG
