module
public import BHPT.PathCHostBank

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

/-- F uses the J₁ masks unchanged after the C draw, so here too
the only guest-column estimate is on two unpaired physical labels. -/
structure LongBase {g : Nat} (A : List V) (o : V) (H : Graph (hostOrder b))
    (free : Fin g→V→Bool) (u d ξ : Rat) : Prop where
  row : ∀ i, Marginal A o H d ξ (free i) u
  pair : ∀ x y : V, x≠y → x≠o → y≠o →
    Near (((List.finRange g).countP (fun i => free i x && free i y)):Rat)
      (u*u*(g:Rat)) ξ

/-- Scalar-only feasibility; three root counts (0,1,2), all
independent of the draws, endpoints and path inventory. -/
structure LongBudget (b g h l : Nat) (u d ξ err Δ ΔD α τ : Rat) : Prop where
  α0 : 0≤α
  τ0 : 0≤τ
  reserve : ∀ j : Nat, j≤2 →
    ((4*(hostOrder b/h):Nat):Rat)+Δ*(hostOrder b:Rat) ≤
      ((u*(b:Rat)*d^j-err)*α^j-ΔD*(hostOrder b:Rat))*τ^j
  common : (g:Rat) ≤ (l:Rat)*(u*u*(g:Rat)-ξ)

theorem long_support {A : List V} {L : SideLayout b} {H G : Graph (hostOrder b)}
    {S : List (V→Bool)} {d ξ z u Δ ΔD α τ : Rat} {r n g h l : Nat}
    {J : FProgram (hostOrder b) g n}
    (P : Panel A L H G S d ξ z r)
    {color : V→Bool} (c : Color L color)
    (all : Supported A L.special H S d ξ 0 full 1)
    (pre : LongBase A L.special H J.free u d ξ) (off : ∀ i,J.free i L.special=false)
    (mem : ∀ i,J.free i∈S)
    (bills : LongBudget b g h l u d ξ (radius r 0 ξ z) Δ ΔD α τ) :
    FSupport L G J color h l Δ ΔD α τ := by
  constructor
  · intro i k X nd len active
    have e := site_price P c all (fixed (mem i) (pre.row i))
      (off i) k X nd (by omega) (fun x hx eq => active (eq ▸ hx))
    have low : u*(b:Rat)*d^X.length-radius r 0 ξ z ≤ (onSide G (J.free i) color k X:Rat) := by
      have t := e.down; grind only
    apply Rat.le_trans (bills.reserve _ len)
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg bills.τ0)
    have monotone {a c : Rat} (e : a≤c) (v : Rat) : a-v ≤ c-v := by grind only
    exact monotone (Rat.mul_le_mul_of_nonneg_right low (Rat.pow_nonneg bills.α0)) _
  · intro x y ne ax ay
    have e := (pre.pair x y ne ax ay).down
    have low : u*u*(g:Rat)-ξ ≤ ((goodRows J x y).length:Rat) := by
      unfold goodRows
      rw [←List.countP_eq_length_filter]
      grind only
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    exact Rat.le_trans bills.common (Rat.mul_le_mul_of_nonneg_left low Rat.natCast_nonneg)

end BHPT.PathCase.StageG.CPanel
