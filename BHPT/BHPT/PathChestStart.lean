module
public import BHPT.PathChestOriginal

@[expose] public section

/-! Finite front end for the triangle engine. All parameters are
natural numbers except the rational target density p. -/

namespace BHPT.PathCase.Engine

/-- u is the common guest/mask reciprocal. a is the shrink
factor, m a floor required for downstream level operations, t
the desired absolute precision denominator, k a density
reciprocal. No parameter depends on a choice of orientation. -/
def startCut (u a m t k : Nat) :=
  max (cyclicCutoff u (2*t)) (vortexCut a m t (2*k^8))

theorem orient_and_reserve {b j u P Q r H a m t k : Nat}
    {C : Chest b j} {p : Rat} (M : MaskCounts C u P Q r H) (rSmall : r ≤ b)
    (pairs : SidePairs C H r) (hp : 0 ≤ p ∧ p ≤ 1) (kp : 0 < k)
    (thick : 1 ≤ k*p) (base : RawLinks C p t) (ratio : 4*(2*k^8) ≤ a)
    (budget : 2*k^8 ≤ t) (prec : cyclicPrecision u (2*t) ≤ H)
    (big : startCut u a m t k ≤ b) :
    ∃ A, C.Frame A ∧
      (∀ (L : List (Literal b j)) (h : Literal.Lawful L),
        L.length ≤ 8 → (Literal.test C L h).released C A (b/(2*t))) ∧
      ∃ I O V B R, Vortex (full C A) a (max m (bottomOrder a t)) t p
        (List.finRange b) I O V B R := by
  have hi : 1 ≤ k^8 := Nat.pow_pos kp
  have low : 2 ≤ t := by omega
  obtain ⟨A,f,q⟩ := cyclic_frame M rSmall pairs (w:=2*t)
    (by omega) prec (Nat.le_trans (Nat.le_max_left ..) big)
  have reg := released_density f base (by omega) (Nat.le_refl _) q
  have rich := regular_reach reg hp kp thick budget
  exact ⟨A,f,q,oriented_tower f ratio (by omega) low hp
    (Nat.le_trans (Nat.le_max_right ..) big) rich reg⟩

end BHPT.PathCase.Engine
