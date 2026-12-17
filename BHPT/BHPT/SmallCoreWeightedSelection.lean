module
public import BHPT.SmallCoreWeightedStopped

@[expose] public section

/-! Single-trace tiny-site selection with the exact native final
ledger, not an independently existential final state for each test. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs Coins Nibble
open Chronology (Ledger Task)

variable {F : Family b} {r p : Nat}

structure Test (F : Family b) (p r : Nat) (B : Rat) where
  read : Ledger F r→Task F p r→Fin b→Rat
  bounded : ∀ S t x,0≤read S t x ∧ read S t x≤B
  negative : Bool

namespace Program
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b}
  {stop : Ledger F r→Bool} {weight : Fin b→Rat} {positive : ∀ x,0<weight x}
  {S : Ledger F r} {T : List (Task F p r)} {R : Run b T.length} {B : Rat}

/-- Selected tiny-site estimates are simultaneously actual paid
contributions, each compared with its own entered compensator,
with one common endpoint and preserved on the same original slots. -/
theorem tiny_paid_selection (D : Program P mode a stop weight positive S T R)
    (B0 : 0≤B) (W : List (Test F p r B)) (N K : Nat) (z : Rat) (z0 : 0<z)
    (large : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (means : ∀ e∈W,∀ tr,R.Reached tr→((D.score B0 e.read e.bounded).observed tr).2≤2)
    (many : (4:Rat)*(W.length:Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ tr,R.Reached tr ∧
      (∀ e∈W, ∃ u, Paid (P:=P) (mode:=mode) (stop:=stop) e.read S T tr (D.realized tr) u ∧
        (if e.negative then ((D.score B0 e.read e.bounded).observed tr).2-u
          else u-((D.score B0 e.read e.bounded).observed tr).2)<z) := by
  let f (e : Test F p r B) := (D.score B0 e.read e.bounded,e.negative)
  let V := W.map f
  have h (e : Score B R × Bool) (he : e∈V) (tr : List (Fin b)) (live : R.Reached tr) :
      (e.1.observed tr).2≤2 := by
    obtain ⟨d,dm,de⟩ := List.mem_map.mp he
    subst e
    exact means d dm tr live
  have m : (4:Rat)*(V.length:Rat)+1≤(2:Rat)^dyadicOrder N K := by
    simp only [V,List.length_map]
    exact many
  obtain ⟨tr,live,g⟩ := tiny_select_trace B0 V N K z z0 large tiny h m
  refine ⟨tr,live,?_⟩
  intro e he
  let O := (D.score B0 e.read e.bounded).observed tr
  let u := (D.score B0 e.read e.bounded).rawTotal tr
  refine ⟨u,D.reached_paid tr live B0 e.read e.bounded,?_⟩
  have e0 : O.1+O.2=u := (D.score B0 e.read e.bounded).observed_parts tr live
  have c := g (f e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  change (if e.negative then -O.1 else O.1)<z at c
  change (if e.negative then O.2-u else u-O.2)<z
  cases d : e.negative <;> simp [d] at c ⊢ <;> grind

end Program
end BHPT.SmallCore.BlockEligibility.Weighted
