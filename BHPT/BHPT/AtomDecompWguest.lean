module
public import BHPT.AtomDecompWrow

@[expose] public section

/-! Actual width conditions from the original tree. Restricting a
row to one guest does not charge the other guests even at width
zero. The grouped menu has a different peak and denominator. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble Decomp
variable {g K v N t : Nat} {F : Family g} {U : AtomDecomposition F K}
    {L : Fin g→Nat}

def atOne (a : Fin g) (w : ChargeRow F) : ChargeRow F := fun i x =>
  if i=a then w i x else 0

def oneTest (a : Fin g) (b : Scaffold.Coefficient F v) : Scaffold.Coefficient F v :=
  fun i x y => if i=a then b i x y else 0

theorem Dominated.one {b : Scaffold.Coefficient F v} {w : ChargeRow F} {C : Rat}
    (d : Dominated b w C) (a : Fin g) : Dominated (oneTest a b) (atOne a w) C := by
  constructor
  intro i x y
  by_cases h : i=a
  · simpa only [oneTest,atOne,ite_eq_left h] using d.column i x y
  · simp [oneTest,atOne,Box,h]

theorem one_mass (U : AtomDecomposition F K) (a : Fin g) (w : ChargeRow F) :
    U.mass (atOne a w)≤((U a).anchors.map (w a)).sum := by
  let J := (List.finRange g).filter (fun i => decide (i=a))
  let f (i : Fin g) := ((U i).anchors.map (w i)).sum
  have sub : J⊆[a] :=
    fun _ h => List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
  have e : U.mass (atOne a w)=(J.map f).sum := by
    rw [mass,Orientation.series_map]
    dsimp only [J]
    rw [Tariff.filter]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases h : i=a
    · subst i
      rw [show atOne a w a=w a by funext x; simp [atOne]]
      simp [f]
    · rw [show atOne a w i=(fun _ => 0) by funext x; simp [atOne,h]]
      simp [h,DegreeLedger.sum_map_const]
  rw [e]
  simpa only [List.map_singleton,List.sum_singleton] using
    Tariff.nodup_le ((List.nodup_finRange _).filter _) sub f

theorem guest_price (B : U.Costed t N L) (fit : ∀ i,(F i).order≤N)
    (nh : U.NoHubPredecessor) (N0 : 0<N) (deg : U.NonhubCap (topCut t K N))
    (thin : topCut t K N*logPower N≤N) (a : Fin g) :
    U.RowPrice (atOne a (U.tariff [])) N N (5*K) 6 := by
  have m := tariff_modest B nh fit []
  have z : U.offHubs (atOne a (U.tariff [])) := by
    intro i x h
    simp [atOne,m.none i x h]
  refine ⟨N0,z,?_,Nat.le_trans (U.one_mass a _) ?_⟩
  · intro i x _
    by_cases h : x∈(U i).hubs
    · rw [z i x h,Nat.zero_mul]
      exact Nat.zero_le _
    by_cases eq : i=a
    · have k : (U.tariff []) i x≤5*K*topCut t K N := by
        rw [tariff,fixed_here B]
        exact Nat.le_trans (U.source_degree B i x) (Nat.mul_le_mul_left _ (deg i x h))
      have s : N.log2^3≤logPower N :=
        Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_right 2 N.log2) 3)
          (Nat.pow_le_pow_right (by omega : 0<max 2 N.log2) (by decide : 3≤10))
      rw [atOne,ite_eq_left eq]
      exact Nat.le_trans (Nat.mul_le_mul k s)
        (by rw [Nat.mul_assoc (5*K)]; exact Nat.mul_le_mul_left _ thin)
    · simp [atOne,eq]
  · simpa only [List.length_nil,Nat.pow_zero,Nat.one_mul] using m.row a

theorem group_price (B : U.Costed t N L) (fit : ∀ i,(F i).order≤N)
    (nh : U.NoHubPredecessor) (few : g≤2*N) (N0 : 0<N) (big : 16≤N.log2)
    (p : List Hop) (short : p.length≤2) : U.RowPrice (U.tariff p) N (N*N) 24 48 := by
  have m := modest_short B nh fit p short
  refine ⟨Nat.mul_pos N0 N0,m.none,?_,tariff_short_total B nh fit few p short⟩
  intro i x a
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (m.point i x a) (log_cube N big)

end BHPT.AtomPrep.AtomDecomposition
