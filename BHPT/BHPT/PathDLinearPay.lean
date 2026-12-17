module
public import BHPT.PathDLinearCells

@[expose] public section

/-! Reprice the original counts with explicit scalar invoice. Every
needed centre is signed before application of its additive allowance. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

open DLaw

def central (F p d : Rat) (b k : Nat) :=
  effective F p .x*baseSize b d k + effective F p .y*baseSize b d k

def adjacency (F p d : Rat) (b q : Nat) :=
  2*(q:Rat)*d+(effective F p .z*baseSize b d 1+effective F p .z*baseSize b d 1)

structure Margins (b j q : Nat) (δ : Role→Rat) (F p α ξ g d w u r v o a χ z eRow eCol : Rat) : Prop where
  p0 : 0≤p
  p1 : p≤1
  d0 : 0≤d
  d1 : d≤1
  ξ0 : 0≤ξ
  prices : Agreement F p δ α
  pure : ξ≤u
  basic : (ξ+ξ)+(b:Rat)*α ≤ u-eRow
  guest : 16*ξ+(j:Rat)*(4*α) ≤ r-eCol
  old : ∀ s,Near (effective F p (bank s)*g) o (a-eCol-(ξ+ξ))
  pool : ∀ k : Nat,k≤2 → Near (central F p d b k) (w*d^k) (v-(eRow+eRow)-((ξ+ξ)+(ξ+ξ)))
  hits : Near (adjacency F p d b q) χ (z-(eRow+eRow)-(ξ+(ξ+ξ)))

variable {D} {R : Resources (eligible D) q} {δ : Role→Rat}
  {F p α ξ g d w u r v o a χ z : Rat}

private theorem join {x y z e : Rat} (a : Near x y e) {t : Rat}
    (b : Near y z (t-e)) : Near x z t := (a.combine b).grow (by grind only)

private theorem join_pair {x y c d s t : Rat} (a : Near x c s) (b : Near y d t) :
    Near (x+y) (c+d) (s+t) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  exact ⟨by grind only,by grind only⟩

private theorem scalar_row (b k : Nat) (d0 : 0≤d) (d1 : d≤1)
    (fit : Agreement F p δ α) (c : Role) :
    Near (effective F p c*baseSize b d k) (δ c*baseSize b d k) ((b:Rat)*α) := by
  have hi : d^k≤1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Rat.pow_succ]
      have x := Rat.mul_le_mul_of_nonneg_right ih d0
      rw [Rat.one_mul] at x
      exact Rat.le_trans x d1
  have y := Rat.mul_le_mul_of_nonneg_right hi (Rat.natCast_nonneg (a:=b))
  rw [Rat.one_mul] at y
  have z := (fit.prices c).2.2.scale
    (Rat.mul_nonneg (Rat.pow_nonneg (n:=k) d0) (Rat.natCast_nonneg (a:=b)))
  rw [Rat.mul_comm _ (effective F p c),Rat.mul_comm _ (δ c)] at z
  exact z.grow (Rat.mul_le_mul_of_nonneg_right y fit.ε0)

theorem from_census (flat : Flat D R p) (C0 : Measured D F d ξ g)
    (m : Margins b j q δ F p α ξ g d w u r v o a χ z R.rowErr R.colErr) :
    Forecast D R δ d w u r v o a χ z := by
  refine ⟨C0.active,?_,?_,?_,?_,?_,?_⟩
  · intro c A ha
    rw [aimed_mass]
    exact (C0.physical c A ha).grow m.pure
  · intro i c A ha hl
    rw [line_mean flat,line_mass]
    have e := thin_near m.p0 m.p1 m.ξ0 (C0.row i c A ha hl) c
    rw [thin_scale] at e
    exact (e.combine (scalar_row b _ m.d0 m.d1 m.prices c)).grow m.basic
  · intro W h
    rw [col_mean flat]
    have base (A : List (Site b)) (ha : SignedWord A) :
        Near (((List.finRange j).map fun i => body (cost D i) A).sum)
          (guestProduct j (incoming F) A) ξ := by
      rw [old_product]
      exact C0.words A ha
    have q := signed_words m.p0 m.p1 m.ξ0 base W h
    exact (q.combine (guest_close m.prices j W h.1)).grow m.guest
  · intro x s y h
    rw [old_mean flat]
    have a := thin_near m.p0 m.p1 m.ξ0 (C0.old x s y h) (bank s)
    rw [thin_scale] at a
    exact join a (m.old s)
  · intro i A nd hl ac
    rw [pool_mean flat,pool_mean flat]
    have lane (s : Bool) := thin_near m.p0 m.p1 m.ξ0 (C0.pool i s A nd hl ac) (bank s)
    have e := join_pair (lane false) (lane true)
    simp only [thin_scale] at e
    exact join e (m.pool A.length hl)
  · intro i x ac hx
    rw [picked_mean flat,picked_mean flat]
    have delta (s : Bool) :
        Near (thin p (rowHits D i (nearSite L G s x)) .z)
          (effective F p .z*baseSize b d 1) ξ := by
      have t := (C0.nearby i x ac hx s).scale m.p0
      have cap := Rat.mul_le_mul_of_nonneg_right m.p1 m.ξ0
      rw [Rat.one_mul] at cap
      rw [←Rat.mul_assoc p (incoming F .z)] at t
      exact t.grow cap
    exact join (join_pair (C0.adjacent i x ac hx) (join_pair (delta false) (delta true))) m.hits

end BHPT.PathCase.StageG.Arm
