module
public import BHPT.PathChestWords

@[expose] public section

/-! From the original two-label side tests to a simultaneous
degree-prescribed orientation on the complete chest language. -/
namespace BHPT.PathCase
variable {b j t P Q r H w : Nat} {C : Chest b j}

def sideReciprocal (t : Nat) := 4*(t*t)*(t*t)
def cyclicCutoff (t w : Nat) :=
  max 10 (frameCutoff 16 (sideReciprocal t) w)
def cyclicPrecision (t w : Nat) := trialPrecision (sideReciprocal t) w

/-- Two undirected incidences on one side. The original density
is 2jr/[b(b-1)] rather than jr/b². -/
def SidePairs (C : Chest b j) (H r : Nat) :=
  ∀ s u v ne, Band H (2*(j*r)*(2*(j*r))*b) ((b*(b-1))*(b*(b-1)))
    ((SideProbe.path s u v ne).raw C)

theorem side_supply (M : MaskCounts C t P Q r H) (S : SidePairs C H r) :
    SideDensity C (sideReciprocal t) := by
  intro s u v ne
  let N := (SideProbe.path s u v ne).raw C
  let d := j*r
  have b0 := M.hierarchy.ledger.positive
  have h0 : 0 < H := Nat.lt_of_lt_of_le (by decide) M.hierarchy.ledger.accuracy
  have h2 : 2 ≤ H := Nat.le_trans (by decide) M.hierarchy.ledger.accuracy
  have count : 2*(d*d)*b ≤ ((b*b)*(b*b))*N := by
    let G := 2*(d*d)*b
    have h := (S s u v ne).lower
    have id : 2*(j*r)*(2*(j*r))*b = 2*G := by unfold G d; ac_rfl
    rw [id] at h
    have hl : 2*G ≤ H*G := Nat.mul_le_mul_right _ h2
    have lb : b*(b-1) ≤ b*b := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have ub : H*(b*(b-1)*(b*(b-1)))*N ≤ H*(b*b*(b*b))*N :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul lb lb))
    apply Nat.le_of_mul_le_mul_left _ h0
    change H*G ≤ H*(b*b*(b*b)*N)
    rw [← Nat.mul_assoc H (b*b*(b*b)) N]
    change H*(2*G) ≤ H*(b*(b-1)*(b*(b-1)))*N + 2*G at h
    rw [Nat.mul_left_comm H 2] at h
    omega
  have d0 : b*b ≤ t*t*d := by
    have q := Nat.mul_le_mul M.hierarchy.guest_floor M.hierarchy.rows_floor
    exact Nat.le_trans q (Nat.le_of_eq (by unfold d; ac_rfl))
  have pg := Nat.mul_le_mul d0 d0
  have bp := Nat.mul_pos (Nat.mul_pos b0 b0) (Nat.mul_pos b0 b0)
  apply Nat.le_of_mul_le_mul_left _ bp
  calc
    b*b*(b*b)*(8*b) ≤ (t*t*d*(t*t*d))*(8*b) := Nat.mul_le_mul_right _ pg
    _ = sideReciprocal t * (2*(d*d)*b) := by
      rw [show (8:Nat)=4*2 from rfl]
      unfold sideReciprocal
      ac_rfl
    _ ≤ sideReciprocal t * (b*b*(b*b)*N) := Nat.mul_le_mul_left _ count
    _ = b*b*(b*b)*(sideReciprocal t*N) := by ac_rfl

/-- No input orientation, no roster parameter and no numerical
switch budgets remain.  Every literal conjunction of length at
most eight with distinct oriented centre-colour pairs is covered. -/
theorem cyclic_frame (M : MaskCounts C t P Q r H) (rSmall : r ≤ b)
    (S : SidePairs C H r) (w0 : 0 < w) (prec : cyclicPrecision t w ≤ H)
    (big : cyclicCutoff t w ≤ b) :
    ∃ A, C.Frame A ∧ ∀ (L : List (Literal b j)) (h : Literal.Lawful L),
      L.length ≤ 8 → (Literal.test C L h).released C A (b/w) := by
  have tp := Nat.mul_pos M.hierarchy.tpos M.hierarchy.tpos
  have sp : 0 < sideReciprocal t := Nat.mul_pos (Nat.mul_pos (by decide) tp) tp
  obtain ⟨A,p,ok⟩ := orient_from_counts M rSmall (side_supply M S) sp w0 prec
    (K := 16) (Nat.le_trans (Nat.le_max_right ..) big)
    (Literal.polynomial C (Nat.le_trans (Nat.le_max_left ..) big) M.hierarchy.guests)
    (Literal.eight C) (Literal.complete C)
  exact ⟨A,p,fun L h hl => ok _ (Literal.admitted C L h hl)⟩

end BHPT.PathCase
