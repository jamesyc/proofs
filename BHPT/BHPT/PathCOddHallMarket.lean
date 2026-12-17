module
public import BHPT.PathCOddHallScalars
public import BHPT.PathProgramBMarket

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge TerminalMoments
variable {b m : Nat} {Fam : Family m} {B : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

theorem paid_odd_market {o : V} {raw : Fin m→V→Bool} {J₀ J₁ J₂ : List (Fin m)}
    (budget : BudgetB I) (nd : J₂.Nodup) (card : J₂.length≤hostOrder b)
    {δ d ξ : Rat} (δ0 : 0<δ) (δ1 : δ≤1) (d0 : 0<d)
    {w : Fin m→Rat} (weights : ∀ i,δ≤w i) {u : Rat} (ud : δ≤u) (u1 : u≤1)
    (rates : ∀ i∈J₂,w i=u) {ε : Rat} (e0 : 0<ε) (eC : ε≤hallEps δ d)
    (n2 : 2≤hostOrder b) (draw : hallDrawCut ε≤hostOrder b)
    (rounding : 1≤ε*(hostOrder b:Rat))
    (abundance : 4≤hallGamma δ*(δ^3*d^2)*(hostOrder b:Rat))
    (T : RawThin.BMarket I.residual raw J₀ J₁ J₂ d w ξ)
    (aSmall : ((OddActual.anchored I o).length:Rat)≤(d*(hostOrder b:Rat))/4)
    (supply : 3*(d*(hostOrder b:Rat))≤u*(J₂.length:Rat))
    (ratio : 4*ξ≤u*u*(J₂.length:Rat))
    (tail : ξ≤hallGamma δ*(d*(hostOrder b:Rat))*(δ*δ)) :
    ∃ H : OddHallInput I o raw, H.Z=J₂.filter (fun i=>raw i o) := by
  let N := (hostOrder b:Rat)
  let P := d*N
  let L := (J₂.length:Rat)
  let Z := J₂.filter (fun i=>raw i o)
  let γ := hallGamma δ
  have γ0 : 0≤γ := Rat.mul_nonneg (Rat.le_of_lt δ0) (by decide +kernel)
  have P0 : 0≤P := Rat.mul_nonneg (Rat.le_of_lt d0) Rat.natCast_nonneg
  have γP : 0≤γ*P := Rat.mul_nonneg γ0 P0
  have δn := Rat.le_of_lt δ0
  have un := Rat.le_trans δn ud
  have L0 : 0≤L := Rat.natCast_nonneg
  have square := Rat.mul_le_mul_of_nonneg_right δ1 δn
  rw [Rat.one_mul] at square
  have W : Near (Z.length:Rat) (u*L) ξ := by
    have R := T.roster J₂ (Or.inr (Or.inr rfl)) card u rates [o] (by simp) (by simp)
    simpa only [List.all_cons,List.all_nil,Bool.and_true,List.length_cons,List.length_nil,
      Nat.zero_add,Rat.pow_one,List.countP_eq_length_filter] using R
  have s := Rat.mul_le_mul_of_nonneg_left u1 (Rat.mul_nonneg un L0)
  have c : u*u*L≤u*L := by rw [Rat.mul_one] at s; grind only
  have c' : 4*ξ≤u*L := Rat.le_trans ratio c
  have wl := W.down
  have wu := W.up
  have low : 2*P≤(Z.length:Rat) := by change 3*P≤u*L at supply;grind only
  have rev (x : V) : δ/2*(Z.length:Rat)≤((Z.countP fun i=>raw i x):Rat) := by
    by_cases eq : x=o
    · subst x
      have k : Z.countP (fun i=>raw i o)=Z.length := List.countP_eq_length.mpr
        (fun i hi=>(List.mem_filter.mp hi).2)
      rw [k]
      have l : δ/2≤1 := by simp only [Rat.div_def];grind only
      simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right l (Rat.natCast_nonneg (a:=Z.length))
    have R := T.roster J₂ (Or.inr (Or.inr rfl)) card u rates [o,x]
      (by simp [Ne.symm eq]) (by simp)
    simp only [List.all_cons,List.all_nil,Bool.and_true,List.length_cons,List.length_nil,
      Nat.zero_add,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at R
    rw [show J₂.countP (fun i=>raw i o && raw i x)=Z.countP (fun i=>raw i x) by
      unfold Z; simp only [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]] at R
    have rl := R.down
    have h : 0≤δ/2 := Rat.mul_nonneg δn (by decide +kernel)
    have z := Rat.mul_le_mul_of_nonneg_left wu h
    have y := Rat.mul_le_mul_of_nonneg_right ud (Rat.mul_nonneg un L0)
    have D : δ*(u*L)≤u*u*L := by simpa only [Rat.mul_assoc] using y
    have t := Rat.mul_le_mul_of_nonneg_left ratio δn
    have r := Rat.mul_le_mul_of_nonneg_right δ1 (Rat.mul_nonneg (Rat.mul_nonneg un un) L0)
    rw [Rat.one_mul] at r
    have h' : 4*(δ*ξ)≤u*u*L := by grind only
    simp only [Rat.div_def] at *
    grind only
  have tγ : ξ≤γ*P := by
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans square δ1) γP
    rw [Rat.mul_one] at h
    exact Rat.le_trans tail h
  have lo (i : Fin m) : ((1-2*γ)*P)*w i≤
      ((PathMenu.eligible (k:=0) I.residual (fun _=>raw i) 0 [o]).length:Rat) := by
    have r := (T.guest i [o] (by simp) (by simp)).down
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.pow_one] at r
    have m := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans square (weights i)) γP
    grind only
  have hi (i j : Fin m) (ne : i≠j) :
      ((PathMenu.eligible (k:=0) I.residual (fun _ x=>raw i x && raw j x) 0 [o]).length:Rat)≤
      ((1+2*γ)*P)*w i*w j := by
    have r := (T.cross i j ne o).up
    have p := Rat.mul_le_mul_of_nonneg_right (weights i) δn
    have q := Rat.mul_le_mul_of_nonneg_left (weights j) (T.unit i).1
    have k := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans p q) γP
    grind only
  exact paid_odd_from_static budget Z (nd.filter _) (fun i hi=>(List.mem_filter.mp hi).2)
    δ0 δ1 d0 w weights e0 eC n2 draw rounding abundance
    (Nat.le_trans (List.length_filter_le ..) card) low rev aSmall ((T.degree o).grow tγ)
    (fun i _=>lo i) hi

end BHPT.PathCase.StageG.CPanel
