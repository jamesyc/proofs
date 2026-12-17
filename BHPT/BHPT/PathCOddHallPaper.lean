module
public import BHPT.PathCOddSourceTests
public import BHPT.PathCOddHallActual

@[expose] public section

/-! The paper's C.1 Hall cut is implied by checked explicit scalar
windows; the exceptional term is 2|X|N (below the paper's 3|X|N).
Here pN is a single positive cardinal scale, not a probability. -/
namespace BHPT.PathCase.OddRow

theorem stageB_hall_margin (γ pN target : Rat)
    (γ0 : 0<γ) (p0 : 0<pN)
    (threshold : target≤(1-9*γ)*pN) :
    target*((1+2*γ)*pN+γ*pN)<((1-2*γ)*pN)*((1-2*γ)*pN) := by
  have t0 : 0≤1+3*γ := by grind
  have big : (1+2*γ)*pN+γ*pN=(1+3*γ)*pN := by
    rw [←Rat.add_mul]
    have eq : 1+2*γ+γ=1+3*γ := by grind
    rw [eq]
  have f0 : 0≤γ*γ := Rat.mul_nonneg (Rat.le_of_lt γ0) (Rat.le_of_lt γ0)
  have poly : (1-9*γ)*(1+3*γ)<(1-2*γ)*(1-2*γ) := by
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.mul_add,Rat.neg_mul,Rat.mul_neg]
    grind
  have h := Rat.mul_lt_mul_of_pos_right (Rat.mul_lt_mul_of_pos_right poly p0) p0
  have m := Rat.mul_le_mul_of_nonneg_right threshold (Rat.mul_nonneg t0 (Rat.le_of_lt p0))
  have left : ((1-9*γ)*pN)*((1+3*γ)*pN)=((1-9*γ)*(1+3*γ))*pN*pN := by
    rw [←Rat.mul_assoc, Rat.mul_assoc (1-9*γ), Rat.mul_comm pN (1+3*γ), ←Rat.mul_assoc]
  have right : ((1-2*γ)*pN)*((1-2*γ)*pN)=((1-2*γ)*(1-2*γ))*pN*pN := by
    rw [←Rat.mul_assoc, Rat.mul_assoc (1-2*γ), Rat.mul_comm pN (1-2*γ), ←Rat.mul_assoc]
  rw [big,right]
  rw [left] at m
  grind only

end BHPT.PathCase.OddRow

namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge BHPT.Coins BHPT.Nibble
variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}

theorem odd_payment_from_B
    (o : Fin (hostOrder b)) (raw : Fin m→Fin (hostOrder b)→Bool)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (budget : BudgetB A) (room : (OddActual.anchored A o).length≤A.residual.degree o)
    (Z : List (Fin m)) (zd : Z.Nodup) (free : ∀ i∈Z,raw i o=true)
    (K extra : Nat) (p ε : Rat) (ε0 : 0<ε) (pOK : 0≤p ∧ p≤1)
    (card : Z.length≤hostOrder b) (many : hostOrder b+1≤(hostOrder b)^K)
    (large : rawCutoff K ε 2≤hostOrder b)
    (massLower : (oddPassingQuota A o:Rat)*(hostOrder b:Rat)⁻¹+ε≤p*(Z.length:Rat)*(hostOrder b:Rat)⁻¹)
    (massUpper : p*(Z.length:Rat)*(hostOrder b:Rat)⁻¹+ε≤
      ((oddPassingQuota A o+extra:Nat):Rat)*(hostOrder b:Rat)⁻¹)
    (lo q : Nat) (reverse : ∀ x,((lo+extra:Nat):Rat)*(hostOrder b:Rat)⁻¹+ε≤
      p*((Z.countP fun i => raw i x):Rat)*(hostOrder b:Rat)⁻¹)
    (w : Fin m→Rat) (δ γ pN : Rat)
    (δ0 : 0<δ) (γ0 : 0<γ) (γ1 : 9*γ≤1) (p0 : 0<pN)
    (weight : ∀ i,δ≤w i)
    (degreeB : ∀ i,i∈OddActual.anchored A o ∨ i∈Z →
      let D := (PathMenu.eligible (k:=0) A.residual (fun _ => raw i) 0 [o]).length
      q≤D ∧ ((1-2*γ)*pN)*w i≤(D:Rat))
    (pairsB : ∀ i j,i≠j→
      (((PathMenu.eligible (k:=0) A.residual (fun _ x => raw i x && raw j x) 0 [o]).length):Rat)≤
        ((1+2*γ)*pN)*w i*w j)
    (reserve : 2*(hostOrder b:Rat)≤(γ*pN)*δ*(δ*((q+1:Nat):Rat)))
    (cut : ((A.residual.degree o-2*lo:Nat):Rat)≤(1-9*γ)*pN) :
    ∃ J : OddRow m, J.anchored=OddActual.anchored A o ∧ J.passing⊆Z ∧
      J.passing.length=oddPassingQuota A o ∧ Nonempty (J.OddReceipt A.residual o raw) := by
  have ell0 : 0≤(1-2*γ)*pN :=
    Rat.mul_nonneg (by grind) (Rat.le_of_lt p0)
  have u0 : 0≤(1+2*γ)*pN :=
    Rat.mul_nonneg (by grind) (Rat.le_of_lt p0)
  have ξ0 := Rat.mul_nonneg (Rat.le_of_lt γ0) (Rat.le_of_lt p0)
  have stock := (OddRow.oddNeighbors_nd A.residual o).length_le_of_subset (show
    OddRow.oddNeighbors A.residual o ⊆ List.finRange (hostOrder b) from
    fun x _ => List.mem_finRange x)
  refine odd_sampled_payment o raw closed budget room Z zd free K extra p ε ε0 pOK card many large
    massLower massUpper lo q reverse w δ ((1-2*γ)*pN) ((1+2*γ)*pN) (hostOrder b:Rat)
    (γ*pN) δ0 ell0 u0 ξ0 Rat.natCast_nonneg weight ?_ ?_ ?_ reserve
    (OddRow.stageB_hall_margin γ pN _ γ0 p0 cut)
  · intro i h
    rw [OddRow.stock_read]
    exact degreeB i h
  · intro i j h
    rw [OddRow.stock_read]
    exact pairsB i j h
  · exact Rat.natCast_le_natCast.mpr (by simpa using stock)

end BHPT.PathCase.StageG
