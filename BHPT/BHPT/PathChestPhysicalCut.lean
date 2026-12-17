module
public import BHPT.PathChestFixedRates

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

/-! The unmarked triangle-design theorem and its version retaining
an arbitrary polynomial-size menu of marked probes. Both start from
the literal, un-oriented ledger, with closed thresholds. -/
open Price
variable {j l P Q r H a : Nat} {C : Chest b j} {δ : Role → Rat}

def physicalCut (l k a : Nat) := startCut l a (size k a) (initial k a) k
def physicalPrecision (l k a : Nat) := cyclicPrecision l (2*initial k a)

structure Magnitude (k a : Nat) : Prop where
  pos : 0 < k
  base : 6 ≤ a
  thin : 12000*k*k*k ≤ a
  rich : 4*(2*k^8) ≤ a

theorem ordered_physical (M : MaskCounts C l P Q r H) (rSmall : r ≤ b)
    (pairs : SidePairs C H r) (hp : 0 ≤ p ∧ p ≤ 1) (scale : Magnitude k a)
    (thick : 1 ≤ k*p) (base : RawLinks C p (initial k a))
    (prec : physicalPrecision l k a ≤ H) (big : physicalCut l k a ≤ b) :
    ∃ A L, C.Frame A ∧ C.Cycles A L := by
  obtain ⟨A,f,_,I,O,V,B,R,g⟩ := orient_and_reserve M rSmall pairs hp scale.pos
    thick base scale.rich (first_bound k scale.base) prec big
  have good := calibrated scale.pos scale.base scale.thin hp thick
  obtain ⟨L,K,h,_⟩ := literal_cascade f good g [] (by simp) (by simp)
  exact ⟨A,L++K,f,h⟩

theorem measured_physical (M : MaskCounts C l P Q r H) (rSmall : r ≤ b)
    (pairs : SidePairs C H r) (hp : 0 ≤ p ∧ p ≤ 1) (scale : Magnitude k a)
    (thick : 1 ≤ k*p) (base : RawLinks C p (initial k a))
    (guest : MixedLinks C p δ (initial k a))
    (prec : physicalPrecision l k a ≤ H) (big : physicalCut l k a ≤ b) :
    ∃ A I O V B R, C.Frame A ∧
      GuestOrder (full C A) C p δ (initial k a:Rat)⁻¹ ∧
      Regular (full C A) (List.finRange b) (List.finRange b) p (initial k a:Rat)⁻¹ ∧
      Vortex (full C A) a (plan k a).m (initial k a) p (List.finRange b) I O V B R ∧
      ∀ menus : List (Check b), (∀ q ∈ menus, Clean (I++O) q) →
        menus.length ≤ (I++O).length^9 →
        ∃ L K : List (Triangle b), C.Cycles A (L++K) ∧
          Receipt (plan k a) ((plan k a).view R I O p) (L.map triple) menus := by
  obtain ⟨A,f,g,I,O,V,B,R,z⟩ := orient_and_reserve M rSmall pairs hp scale.pos
    thick base scale.rich (first_bound k scale.base) prec big
  have good := calibrated scale.pos scale.base scale.thin hp thick
  have ip : 0 < initial k a := Nat.mul_pos (wp k a) (denom_pos k scale.base)
  exact ⟨A,I,O,V,B,R,f,mixed_density f guest ip (Nat.le_refl _) g,
    released_density f base ip (Nat.le_refl _) g,z,literal_cascade f good z⟩

end BHPT.PathCase.Engine.Cascade
