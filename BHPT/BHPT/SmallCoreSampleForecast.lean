module
public import BHPT.SmallCoreSampleNativeRead

@[expose] public section

/-! Two-sided sample expansion reads the same pool-weight ledger as
the sample placement. The large-cut estimate uses actual rectangles;
the small cut uses only the entered denominator floor. -/
namespace BHPT.SmallCore.SampleFactorial
open SafePairs MaskGram

def hitCountIn (P : PoolLayout b p) (i : Fin b) (j : Fin p) (Y : List (Fin b)) : Rat :=
  ((Y.filter (P.allows i j)).length:Rat)

theorem hitCount_cap (P : PoolLayout b p) (i : Fin b) (j : Fin p) (Y : List (Fin b)) :
    0≤hitCountIn P i j Y ∧ hitCountIn P i j Y≤(Y.length:Rat) :=
  ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr (List.length_filter_le _ _)⟩

theorem small_forecast (P : PoolLayout b p) (I Y : List (Fin b)) (L : List (Site b p))
    (A : Rat) (A0 : 0≤A) (b0 : 0<b) (h : Nat) (yl : Y.length=h)
    (floor : ∀ j,(b:Rat)≤23000*(P.minDenom j:Rat))
    (paid : rowMass L (selectedWeight I)≤(101:Rat)/100*A*(h:Rat)) :
    (forecast (readsFor P I Y L)).sum≤A*(h:Rat)*(24500*density b h) := by
  let C : Rat := 23000*density b h
  have B0 := Rat.natCast_pos.mpr b0
  have C0 : 0≤C := Rat.mul_nonneg (by decide) (density_nonneg b h b0)
  have localBound (s : Site b p) : rateFor P Y s.guest s.pool≤C := by
    let D := (P.minDenom s.pool:Rat)
    have D0 : 0<D := Rat.natCast_pos.mpr (P.pos s.pool)
    have h' := hitCount_cap P s.guest s.pool Y
    rw [yl] at h'
    have dep : (rateFor P Y s.guest s.pool)*D=hitCountIn P s.guest s.pool Y :=
      Rat.div_mul_cancel (Rat.ne_of_gt D0)
    have Cdep : C*(b:Rat)=23000*(h:Rat) := by
      have div : density b h*(b:Rat)=(h:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt B0)
      dsimp only [C]
      rw [Rat.mul_assoc,div]
    have w := Rat.mul_le_mul_of_nonneg_left (floor s.pool) C0
    rw [Cdep] at w
    change 23000*(h:Rat)≤C*(23000*D) at w
    have t : (h:Rat)≤C*D := by
      apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<23000)
      grind
    apply Rat.le_of_mul_le_mul_right _ D0
    rw [dep]
    exact Rat.le_trans h'.2 t
  unfold forecast readsFor
  rw [List.map_map]
  change rowMass L (fun s => selectedWeight I s*rateFor P Y s.guest s.pool)≤_
  have fold := rowMass_le L _ (fun s => selectedWeight I s*C) (fun s _ =>
    Rat.mul_le_mul_of_nonneg_left (localBound s) (selectedWeight_range I s).1)
  have shape : (fun s : Site b p => selectedWeight I s*C)=(fun s => C*selectedWeight I s) :=
    funext fun s => Rat.mul_comm _ _
  rw [shape,rowMass_scale] at fold
  have e := Rat.mul_le_mul_of_nonneg_left paid C0
  apply Rat.le_trans (Rat.le_trans fold e)
  have r := Rat.mul_le_mul_of_nonneg_right
    (by decide +kernel : (23000:Rat)*(101:Rat)/100≤24500)
    (Rat.mul_nonneg (Rat.mul_nonneg A0 (Rat.natCast_nonneg (a:=h))) (density_nonneg b h b0))
  dsimp only [C]
  grind

theorem pool_partition (P : PoolLayout b p) (Y : List (Fin b)) :
    rowMass (List.finRange p) (fun j => ((P.inPool j Y).length:Rat))=(Y.length:Rat) := by
  have point (j : Fin p) :
      ((P.inPool j Y).length:Rat)=rowMass Y (fun x => if P.poolOf x=j then 1 else 0) := by
    rw [show (fun x => (if P.poolOf x=j then (1:Rat) else 0))=
      (fun x => if decide (P.poolOf x=j) then 1 else 0) from by funext x; by_cases eq : P.poolOf x=j <;> simp [eq]]
    rw [←rowMass_filter,rowMass_const,Rat.one_mul]
    rfl
  rw [rowMass_congr _ _ _ (fun j _ => point j),rowMass_swap]
  have one (x : Fin b) : rowMass (List.finRange p) (fun j => if P.poolOf x=j then (1:Rat) else 0)=1 := by
    rw [rowMass_point _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]
  rw [rowMass_congr Y _ _ (fun x _ => one x),rowMass_const,Rat.one_mul]

theorem pool_square_budget (P : PoolLayout b p) :
    rowMass (List.finRange p) (fun j => (P.poolSize j:Rat)*(P.poolSize j:Rat))≤(b:Rat)*(b:Rat) := by
  have each (j : Fin p) : (P.poolSize j:Rat)≤(b:Rat) := by
    apply Rat.natCast_le_natCast.mpr
    unfold PoolLayout.poolSize PoolLayout.inPool
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; exact Nat.le_refl _)
  have ub := rowMass_le (List.finRange p) _ (fun j => (b:Rat)*(P.poolSize j:Rat)) (fun j _ =>
    Rat.mul_le_mul_of_nonneg_right (each j) Rat.natCast_nonneg)
  rw [rowMass_scale] at ub
  have eq : rowMass (List.finRange p) (fun j => (P.poolSize j:Rat))=(b:Rat) := by
    have w := pool_partition P (List.finRange b)
    rw [List.length_finRange] at w
    exact w
  rw [eq] at ub
  exact ub

theorem pool_rectangle_sum (P : PoolLayout b p) (I Y : List (Fin b)) (σ ζ : Rat) (ζ0 : 0≤ζ)
    (rect : ∀ j,rowMass I (fun i => hitCountIn P i j Y)≤
      σ*(I.length:Rat)*((P.inPool j Y).length:Rat)+ζ*(P.poolSize j:Rat)*(P.poolSize j:Rat)) :
    rowMass (List.finRange p) (fun j => rowMass I (fun i => hitCountIn P i j Y))≤
      σ*(I.length:Rat)*(Y.length:Rat)+ζ*(b:Rat)*(b:Rat) := by
  have f := rowMass_le (List.finRange p) _ _ (fun j _ => rect j)
  rw [rowMass_add,rowMass_scale,pool_partition] at f
  have eq (j : Fin p) : ζ*(P.poolSize j:Rat)*(P.poolSize j:Rat)=
      ζ*((P.poolSize j:Rat)*(P.poolSize j:Rat)) := Rat.mul_assoc _ _ _
  rw [rowMass_congr _ _ _ (fun j _ => eq j),rowMass_scale] at f
  have w := Rat.mul_le_mul_of_nonneg_left (pool_square_budget P) ζ0
  grind

theorem large_forecast (P : PoolLayout b p) (I Y : List (Fin b)) (L : List (Site b p))
    (A σ ζ : Rat) (A0 : 0≤A) (σ0 : 0<σ) (ζ0 : 0≤ζ) (tiny : ζ≤σ/1000000000)
    (b0 : 0<b) (h : Nat) (il : I.length=h) (yl : Y.length=h) (ind : I.Nodup)
    (hcap : h≤b/2) (hlarge : ¬1000000*h≤b)
    (floor : ∀ j,(99:Rat)/100*σ*(P.poolSize j:Rat)≤(P.minDenom j:Rat))
    (cellPay : ∀ i j, siteMass L i j≤(1001:Rat)/1000*A*(P.poolSize j:Rat)/(b:Rat))
    (rectangle : ∀ j,rowMass I (fun i => hitCountIn P i j Y)≤
      σ*(I.length:Rat)*((P.inPool j Y).length:Rat)+ζ*(P.poolSize j:Rat)*(P.poolSize j:Rat)) :
    (forecast (readsFor P I Y L)).sum≤A*(h:Rat)*((53:Rat)/100) := by
  let C : Rat := ((51:Rat)/50*A)/(σ*(b:Rat))
  have B0 := Rat.natCast_pos.mpr b0
  have σb0 := Rat.mul_pos σ0 B0
  have C0 : 0≤C := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) A0)
    (Rat.le_of_lt (Rat.inv_pos.mpr σb0))
  have CD : C*(σ*(b:Rat))=(51:Rat)/50*A := Rat.div_mul_cancel (Rat.ne_of_gt σb0)
  have per (i : Fin b) (j : Fin p) : siteMass L i j*rateFor P Y i j≤C*hitCountIn P i j Y := by
    let D := (P.minDenom j:Rat)
    let q := (P.poolSize j:Rat)
    have d0 : 0<D := Rat.natCast_pos.mpr (P.pos j)
    have q0 : 0≤q := Rat.natCast_nonneg
    have fee := cellPay i j
    have eq : ((1001:Rat)/1000*A*q/(b:Rat))*(b:Rat)=(1001:Rat)/1000*A*q :=
      Rat.div_mul_cancel (Rat.ne_of_gt B0)
    have h := Rat.mul_le_mul_of_nonneg_right fee (Rat.le_of_lt B0)
    change _≤((1001:Rat)/1000*A*q/(b:Rat))*(b:Rat) at h
    rw [eq] at h
    have a := Rat.mul_le_mul_of_nonneg_left (floor j) C0
    have a' := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt B0)
    have coeff := Rat.mul_le_mul_of_nonneg_right (by decide +kernel :
      (1001:Rat)/1000≤(99:Rat)/100*((51:Rat)/50)) (Rat.mul_nonneg A0 q0)
    have cost : siteMass L i j≤C*D := by
      apply Rat.le_of_mul_le_mul_right _ B0
      change _≤C*D*(b:Rat)
      change C*((99:Rat)/100*σ*q)*(b:Rat)≤C*D*(b:Rat) at a'
      have regroup : C*((99:Rat)/100*σ*q)*(b:Rat)=((99:Rat)/100*q)*(C*(σ*(b:Rat))) := by grind
      rw [regroup,CD] at a'
      grind
    have den : rateFor P Y i j*D=hitCountIn P i j Y := Rat.div_mul_cancel (Rat.ne_of_gt d0)
    apply Rat.le_of_mul_le_mul_right _ d0
    have x := Rat.mul_le_mul_of_nonneg_right cost (hitCount_cap P i j Y).1
    grind
  have comparison (j : Fin p) :
      rowMass I (fun i => siteMass L i j*rateFor P Y i j)≤
        C*rowMass I (fun i => hitCountIn P i j Y) := by
    rw [←rowMass_scale]
    exact rowMass_le I _ _ (fun i _ => per i j)
  rw [forecast_factor P I Y L ind]
  have bound := rowMass_le (List.finRange p) _ _ (fun j _ => comparison j)
  rw [rowMass_scale] at bound
  have r := pool_rectangle_sum P I Y σ ζ ζ0 rectangle
  rw [il,yl] at r
  apply Rat.le_trans bound
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r C0)
  have B1 := Rat.natCast_le_natCast.mpr (show 2*h≤b by omega)
  have B2 := Rat.natCast_le_natCast.mpr (show b≤1000000*h by omega)
  push_cast at B1 B2
  have E0 := Rat.mul_nonneg (Rat.le_of_lt σ0) (Rat.natCast_nonneg (a:=h))
  have u := Rat.mul_le_mul_of_nonneg_left B1 E0
  have v := Rat.mul_le_mul_of_nonneg_left B2 (Rat.le_of_lt B0)
  have comp := Rat.mul_le_mul_of_nonneg_right tiny (Rat.mul_nonneg (Rat.le_of_lt B0) (Rat.le_of_lt B0))
  have w := Rat.mul_le_mul_of_nonneg_left v (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤1/1000000000)
    (Rat.le_of_lt σ0))
  have z : σ*(h:Rat)*(h:Rat)+ζ*(b:Rat)*(b:Rat)≤(501:Rat)/1000*σ*(b:Rat)*(h:Rat) := by grind
  have t := Rat.mul_le_mul_of_nonneg_left z C0
  apply Rat.le_trans t
  have coef := Rat.mul_le_mul_of_nonneg_right
    (by decide +kernel : (501:Rat)/1000*((51:Rat)/50)≤53/100)
    (Rat.mul_nonneg A0 (Rat.natCast_nonneg (a:=h)))
  have conv : C*((501:Rat)/1000*σ*(b:Rat)*(h:Rat))=((501:Rat)/1000*(h:Rat))*(C*(σ*(b:Rat))) := by grind
  rw [conv,CD]
  grind

end BHPT.SmallCore.SampleFactorial
