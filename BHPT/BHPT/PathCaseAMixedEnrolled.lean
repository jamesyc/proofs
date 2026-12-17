module
public import BHPT.PathCaseAMixedDrawBudget
public import BHPT.PathCaseAPreTupleMenu

@[expose] public section

namespace BHPT.PathCase.RawThin.P3Read
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor
variable {v g c D n d M C j : Nat} (R : PathColorRails v C j D n d M c)
    (X : P3Read v g c) (P : BulkPaint v g c) (H : List (HubPlacement v g))

private theorem mixed_cheap (a D k c n d : Nat) :
    a*(2*((D+1)^2)^2)+1≤bulkReadAmplifier a c (max D k) n d ∧
    a*(2*((D+1)^2)^2)+2*k≤bulkReadAmplifier a c (max D k) n d := by
  let w := max D k+1
  let A := 2*w^4
  have w0 : 0<w := by omega
  have A2 : 2≤A := by simpa only [Nat.mul_one] using
    Nat.mul_le_mul_left 2 (Nat.pow_pos (n:=4) w0)
  have sf : (D+1)^4≤w^4 := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_max_left ..)) 4
  have b : a*(2*((D+1)^2)^2)≤a*A := by
    rw [←Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sf)
  have kw : k≤w := Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_right _ _)
  have ka : 2*k≤A := by
    apply Nat.mul_le_mul_left
    exact Nat.le_trans kw (by simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right w0 (show 1≤4 by decide)))
  have W : w^4≤w^(4*(n*(d+1)+1)) := Nat.pow_le_pow_right w0 (by omega)
  have amp : (a+1)*A≤bulkReadAmplifier a c (max D k) n d := by
    unfold bulkReadAmplifier
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    apply Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact Nat.mul_le_mul_left 2 W
  constructor <;> apply Nat.le_trans _ amp <;> rw [Nat.add_mul,Nat.one_mul]
  · exact Nat.add_le_add b (by omega)
  · exact Nat.add_le_add b ka

include R in
theorem all_layer_budgets (names : P.bank.named (rosterHome H)) (rounds : P.rounds=n)
    (degree : ∀ a,(rosterIncidence H a).length≤D)
    (markers : Nat) (few : ∀ i,(X.markers i).length≤markers)
    (once : ∀ a i j,a∈markAddresses (X.markers i)→a∈markAddresses (X.markers j)→i=j)
    (markerBound : markers+1≤2^(C*(v.log2.log2+1)^j))
    (cal : X.column.Calibrated M)
    (arity : X.column.arity+1≤2^(C*(v.log2.log2+1)^j)) :
    VerifiedReadBudget (coordinates v g) (X.early P) (sampleScale v) ∧
    (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (X.column.middle P d k) (sampleScale v)) ∧
    (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (X.column.late P d k ω) (sampleScale v)) := by
  let D' := max D markers
  have t : D'+1≤2^(C*(v.log2.log2+1)^j) := by
    dsimp only [D']
    rw [Nat.max_def]
    split
    · exact markerBound
    · exact R.degree
  have small := bulk_amplifier_from_cutoff C j R.pos v R.large X.column.arity c D' n d M
    arity R.color t R.steps R.reach R.coefficient
  obtain ⟨w,s⟩ := mixed_cheap X.column.arity D markers c n d
  exact ⟨X.early_from_roster P H names D M markers _ R.order R.price (bulk_read_amplifier_pos ..)
    degree cal w s few once small,(R.ordinary_ready P H rounds names degree X.column cal arity).2⟩

end BHPT.PathCase.RawThin.P3Read
