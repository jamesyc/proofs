module
public import BHPT.PathProgramJointPrices
public import BHPT.PathProgramPairPortfolio

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (a0 : 0<a)
    (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤Nat.log2 (hostOrder n))
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (rates : Fin g→Rat)
local notation "N" => (hostOrder n)

local notation "Extra" => (A.priorPairPortfolio s c0 stock cut fine B T prices l0 lv)
include a0 in
theorem master_draw
    (v20 : 20≤N) (rank : K+1≤N) (enough : 3*K+16≤k)
    (big : pathSamplerCutoff w K c b k a δ≤N) (full : hookCutoff (8*k+1) 9 4 δ≤N)
    (z : 0<ζ) (δ0 : 0<δ) (δs : δ≤ζ/8) (ps : π≤ζ/8)
    (amount : ∀ i,0≤rates i ∧ rates i≤G.broad) :
    Nonempty (A.Traced s c0 stock cut fine B T prices l0 lv Extra allow excluded rates δ) := by
  obtain ⟨bc,bo,bg,bl,bi,pin⟩ := A.all_column_prices c0 a0 prices b
  obtain ⟨count,valid⟩ := A.prior_pair_portfolio_static (b:=b) s c0 stock cut fine B T prices l0 lv
    a0 v20 rank bc bo bg bl bi pin
  exact A.trace_draw s c0 a0 stock cut fine B T prices l0 lv Extra allow excluded rates
    v20 rank enough big full z δ0 δs ps amount count valid

variable (area : pathAreaCutoff c≤hostOrder n)

/-- The calibrated normal-and-marked distribution is chosen before
any pigment or priority word. -/
structure Master (δ : Rat) where
  bank : A.X.PathSourceBank A.J G
  trace :
    let Q := A.markedTargets c0 cut s stock fine prices area bank
    A.Traced s c0 stock cut fine bank Q prices l0 lv
      (A.priorPairPortfolio s c0 stock cut fine bank Q prices l0 lv) allow excluded rates δ

include a0 in
theorem master_exists
    (v20 : 20≤N) (rank : K+1≤N) (enough : 3*K+16≤k)
    (big : pathSamplerCutoff w K c b k a δ≤N) (full : hookCutoff (8*k+1) 9 4 δ≤N)
    (z : 0<ζ) (δ0 : 0<δ) (δs : δ≤ζ/8) (ps : π≤ζ/8)
    (amount : ∀ i,0≤rates i ∧ rates i≤G.broad) :
    Nonempty (A.Master s c0 stock cut fine prices l0 lv allow excluded rates area δ) := by
  obtain ⟨Q⟩ := A.bank_exists c0 s prices
  let target := A.markedTargets c0 cut s stock fine prices area Q
  obtain ⟨R⟩ := A.master_draw s c0 a0 stock cut fine Q target prices l0 lv allow excluded rates
    v20 rank enough big full z δ0 δs ps amount
  exact ⟨⟨Q,R⟩⟩

end BHPT.AtomPrep.Parity.PathOpening
