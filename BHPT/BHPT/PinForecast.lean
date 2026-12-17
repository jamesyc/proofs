module
public import BHPT.PinGroupRead

@[expose] public section

namespace BHPT.AtomPrep.PinColor
open Coins Nibble
variable {l r : Nat}

/-- A forecast is computed before any local merges, from the two
protection addresses of an entry and its dyadic floor. -/
def forecast (E : List (Line l r)) (k : Nat) (w : Line l r→Rat) (test : Line l r→Bool)
    (keep : Port l r→Bool) : Rat :=
  ((E.filter test).map (fun e => copyFrequency k (if keep (left e) && keep (right e) then w e else 0))).sum

def forecastReads (E : List (Line l r)) (test : Line l r→Bool) : List (Port l r) :=
  (E.filter test).flatMap (fun e => [left e,right e])

theorem forecast_reads (E : List (Line l r)) (k : Nat) (w : Line l r→Rat) (test : Line l r→Bool) :
    Reads (forecastReads E test) (forecast E k w test) := by
  intro ω σ r
  unfold forecast
  apply congrArg List.sum
  apply List.map_congr_left
  intro e h
  have a := r (left e) (List.mem_flatMap.mpr ⟨e,h,by simp⟩)
  have b := r (right e) (List.mem_flatMap.mpr ⟨e,h,by simp⟩)
  rw [a,b]

theorem forecast_complement_reads (E : List (Line l r)) (k : Nat) (w : Line l r→Rat)
    (test : Line l r→Bool) :
    Reads (forecastReads E test) (fun p => 1-forecast E k w test p) := by
  intro ω σ h
  exact congrArg (fun a => (1:Rat)-a) (forecast_reads E k w test ω σ h)

theorem forecast_product (E : List (Line l r)) (k : Nat) (s : Rat) (w : Line l r→Rat)
    (test spare : Line l r→Bool) (U : List (Port l r)) (nd : U.Nodup)
    (readsIn : forecastReads E test ⊆ U)
    (disjoint : ∀ a∈forecastReads E spare,a∉forecastReads E test) :
    expectation (fun _ => s) U (fun p => forecast E k w test p * (1-forecast E k w spare p))=
     expectation (fun _ => s) U (forecast E k w test) *
      (1-expectation (fun _ => s) U (forecast E k w spare)) := by
  rw [disjoint_reads_product _ _ _ _ nd readsIn disjoint _ _
    (forecast_reads E k w test) (forecast_complement_reads E k w spare),expectation_sub,exp_const]

theorem forecast_mean (E : List (Line l r)) (k : Nat) (s : Rat) (w : Line l r→Rat)
    (test : Line l r→Bool) (U : List (Port l r)) (nd : U.Nodup)
    (readsIn : forecastReads E test ⊆ U) :
    expectation (fun _ => s) U (forecast E k w test)=
      (s*s)*((E.filter test).map (fun e => copyFrequency k (w e))).sum := by
  unfold forecast
  rw [expectation_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e h
  exact protected_entry_law U nd e
    (readsIn (List.mem_flatMap.mpr ⟨e,h,by simp⟩))
    (readsIn (List.mem_flatMap.mpr ⟨e,h,by simp⟩)) s (w e) k

end BHPT.AtomPrep.PinColor

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble

/-- Conditional occupy/vacancy forecasts sometimes decrease on both
coordinates. Pay the correlation error against the *entry's* mass,
not a constant for each unavailable zero-mass entry. -/
theorem relative_entry_vacancy (ε a b p q : Rat)
    (ε0 : 0≤ε) (ε1 : ε≤1) (a0 : 0≤a) (b0 : 0≤b) (b1 : b≤1)
    (hp : (1-ε)*a≤p ∧ p≤a) (hq : (1-ε)*b≤q ∧ q≤b) :
    a*(1-b)-ε*a≤p*(1-q) ∧ p*(1-q)≤a*(1-b)+ε*a := by
  have ep : 0≤(1-ε)*a := Rat.mul_nonneg (by grind) a0
  have eq : 0≤(1-ε)*b := Rat.mul_nonneg (by grind) b0
  have q1 : q≤1 := Rat.le_trans hq.2 b1
  have bot := Rat.mul_le_mul_of_nonneg_right hp.1 (show 0≤1-q by grind)
  have top := Rat.mul_le_mul_of_nonneg_right hp.2 (show 0≤1-q by grind)
  have t := Rat.mul_le_mul_of_nonneg_left (by grind : 1-q≤1-(1-ε)*b) a0
  have w := Rat.mul_le_mul_of_nonneg_left (by grind : 1-b≤1-q) ep
  have fee := Rat.mul_nonneg (Rat.mul_nonneg ε0 a0) b0
  have pay := Rat.mul_le_mul_of_nonneg_left b1 (Rat.mul_nonneg ε0 a0)
  grind

theorem relative_entry_presence (ε a b p q : Rat)
    (ε0 : 0≤ε) (ε1 : ε≤1) (a0 : 0≤a) (b0 : 0≤b)
    (hp : (1-ε)*a≤p ∧ p≤a) (hq : (1-ε)*b≤q ∧ q≤b) :
    a*b-2*ε*a*b≤p*q ∧ p*q≤a*b := by
  have ep : 0≤(1-ε)*a := Rat.mul_nonneg (by grind) a0
  have eq : 0≤(1-ε)*b := Rat.mul_nonneg (by grind) b0
  have q0 : 0≤q := Rat.le_trans eq hq.1
  have bot := Rat.mul_le_mul_of_nonneg_right hp.1 q0
  have top := Rat.mul_le_mul_of_nonneg_right hp.2 q0
  have t := Rat.mul_le_mul_of_nonneg_left hq.2 a0
  have w := Rat.mul_le_mul_of_nonneg_left hq.1 ep
  have ee := Rat.mul_nonneg ε0 ε0
  have fee := Rat.mul_nonneg (Rat.mul_nonneg ee a0) b0
  grind

/-- This last averaging is over protection bits. A local read
certificate is used for the *forecasts*, not falsely for the initial
integer coloring, which may be chosen globally. -/
theorem average_protected_entry_vacancy {α : Type} [DecidableEq α]
    (p : α→Rat) (L : List α) (law : ∀ u∈L,0≤p u ∧ p u≤1)
    (ε : Rat) (ε0 : 0≤ε) (ε1 : ε≤1) (a b A B : (α→Bool)→Rat)
    (domain : ∀ w,0≤a w ∧ 0≤b w ∧ b w≤1)
    (retention : ∀ w,((1-ε)*a w≤A w ∧ A w≤a w) ∧ ((1-ε)*b w≤B w ∧ B w≤b w)) :
    let ref := expectation p L (fun w => a w*(1-b w))
    let live := expectation p L (fun w => A w*(1-B w))
    ref-ε*expectation p L a≤live ∧ live≤ref+ε*expectation p L a := by
  have one w : _ := relative_entry_vacancy ε (a w) (b w) (A w) (B w)
    ε0 ε1 (domain w).1 (domain w).2.1 (domain w).2.2 (retention w).1 (retention w).2
  have l := exp_mono p L law _ _ (fun w => (one w).1)
  have r := exp_mono p L law _ _ (fun w => (one w).2)
  rw [expectation_sub,exp_scale] at l
  rw [exp_add,exp_scale] at r
  exact ⟨l,r⟩

end BHPT.AtomPrep.PinMerge
