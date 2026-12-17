module
public import BHPT.PathCBToOdd

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge TerminalMoments
variable {b m : Nat} {Fam : Family m} {B : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

def hallGamma (δ : Rat) := δ/1000
def hallEps (δ d : Rat) := δ*d/1000
def hallDrawCut (ε : Rat) := rawCutoff 2 ε 2

theorem paid_odd_from_static {o : V} {raw : Fin m→V→Bool}
    (budget : BudgetB I) (Z : List (Fin m)) (zd : Z.Nodup) (free : ∀ i∈Z,raw i o=true)
    {δ d : Rat} (δ0 : 0<δ) (δ1 : δ≤1) (d0 : 0<d)
    (w : Fin m→Rat) (weights : ∀ i,δ≤w i)
    {ε : Rat} (e0 : 0<ε) (eC : ε≤hallEps δ d)
    (n2 : 2≤hostOrder b) (draw : hallDrawCut ε≤hostOrder b)
    (rounding : 1≤ε*(hostOrder b:Rat))
    (abundance : 4≤hallGamma δ*(δ^3*d^2)*(hostOrder b:Rat))
    (card : Z.length≤hostOrder b)
    (lowZ : 2*(d*(hostOrder b:Rat))≤(Z.length:Rat))
    (revZ : ∀ x, (δ/2)*(Z.length:Rat)≤((Z.countP fun i=>raw i x):Rat))
    (aSmall : ((OddActual.anchored I o).length:Rat)≤(d*(hostOrder b:Rat))/4)
    (old : Near (I.residual.degree o:Rat) (d*(hostOrder b:Rat)) (hallGamma δ*(d*(hostOrder b:Rat))))
    (deg : ∀ i,i∈OddActual.anchored I o∨i∈Z →
      ((1-2*hallGamma δ)*(d*(hostOrder b:Rat)))*w i≤
        ((PathMenu.eligible (k:=0) I.residual (fun _=>raw i) 0 [o]).length:Rat))
    (pairs : ∀ i j,i≠j→
      (((PathMenu.eligible (k:=0) I.residual (fun _ x=>raw i x && raw j x) 0 [o]).length):Rat)≤
        ((1+2*hallGamma δ)*(d*(hostOrder b:Rat)))*w i*w j) :
    ∃ H : OddHallInput I o raw, H.Z=Z := by
  let N := (hostOrder b:Rat)
  let P := d*N
  let γ := hallGamma δ
  let e := ε*N
  let n := I.residual.degree o
  let a := (OddActual.anchored I o).length
  let q := oddPassingQuota I o
  let z := (Z.length:Rat)
  let p := ((q:Rat)+3*e)/z
  let extra := natCeil (4*e)
  let lo := natCeil (δ*P/16)
  let Q := natCeil (δ*P/2)
  have N0 : 0<N := Rat.natCast_pos.mpr (by omega)
  have P0 : 0<P := Rat.mul_pos d0 N0
  have pN0 := Rat.le_of_lt P0
  have z0 : 0<z := by
    change 2*P≤z at lowZ
    have h := Rat.mul_pos (by decide +kernel : (0:Rat)<2) P0
    grind only
  have γ0 : 0<γ := Rat.mul_pos δ0 (by decide +kernel)
  have eN0 : 0≤e := Rat.mul_nonneg (Rat.le_of_lt e0) (Rat.le_of_lt N0)
  have gr : 9*γ≤1 := by unfold γ hallGamma; simp only [Rat.div_def];grind only
  have γs : γ≤1/1000 := by unfold γ hallGamma; simp only [Rat.div_def];grind only
  have D0 := old.down
  have D1 := old.up
  change P≤(n:Rat)+γ*P at D0
  change (n:Rat)≤P+γ*P at D1
  change (a:Rat)≤P/4 at aSmall
  have γP := Rat.mul_le_mul_of_nonneg_right γs pN0
  have eEq : e≤(δ*P)/1000 := by
    have b := Rat.mul_le_mul_of_nonneg_right eC (Rat.le_of_lt N0)
    change e≤hallEps δ d*N at b
    have E : hallEps δ d*N=δ*P/1000 := by
      unfold hallEps P
      simp only [Rat.div_def]
      grind only
    rw [E] at b
    exact b
  have eSmall : e≤P/1000 := by
    have q := Rat.mul_le_mul_of_nonneg_right δ1 pN0
    rw [Rat.one_mul] at q
    exact Rat.le_trans eEq (Rat.mul_le_mul_of_nonneg_right q (by decide +kernel))
  have L : 1≤e := rounding
  have room : a≤n := by apply Rat.natCast_le_natCast.mp; simp only [Rat.div_def] at *;grind only
  have div1 : n≤a+2*q+1 := by
    have h := Nat.mod_add_div (n-a) 2
    have j := Nat.mod_lt (n-a) (by decide : 0<2)
    change (n-a)%2+2*q=n-a at h
    omega
  have div2 : 2*q≤n := by
    exact Nat.le_trans (Nat.mul_div_le (n-a) 2) (Nat.sub_le ..)
  have d₁ := Rat.natCast_le_natCast.mpr div1
  have d₂ := Rat.natCast_le_natCast.mpr div2
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at d₁ d₂
  have loq : P/4≤(q:Rat) := by
    simp only [Rat.div_def] at *
    grind only
  have hiq : (q:Rat)≤P := by
    simp only [Rat.div_def] at *
    grind only
  have pm : p*z=(q:Rat)+3*e := Rat.div_mul_cancel (Rat.ne_of_gt z0)
  have pn0 : 0≤p := Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg (by decide +kernel) eN0)) (Rat.le_of_lt (Rat.inv_pos.mpr z0))
  have pn1 : p≤1 := by
    apply Rat.le_of_mul_le_mul_right _ z0
    rw [pm,Rat.one_mul]
    change 2*P≤z at lowZ
    simp only [Rat.div_def] at *
    grind only
  have X := natCeil_between (4*e) (Rat.mul_nonneg (by decide +kernel) eN0)
  have L0 := natCeil_between (δ*P/16)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt δ0) pN0) (by decide +kernel))
  have Q0 := natCeil_between (δ*P/2)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt δ0) pN0) (by decide +kernel))
  change 4*e≤(extra:Rat) ∧ (extra:Rat)<4*e+1 at X
  change δ*P/16≤(lo:Rat) ∧ (lo:Rat)<δ*P/16+1 at L0
  change δ*P/2≤(Q:Rat) ∧ (Q:Rat)<δ*P/2+1 at Q0
  have divN := Rat.inv_mul_cancel N (Rat.ne_of_gt N0)
  have scale (u : Rat) : (u*N⁻¹+ε)*N=u+e := by rw [Rat.add_mul,Rat.mul_assoc,divN,Rat.mul_one]
  have low : (q:Rat)*N⁻¹+ε≤p*z*N⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ N0
    rw [scale,Rat.mul_assoc,divN,Rat.mul_one,pm]
    grind only
  have high : p*z*N⁻¹+ε≤((q+extra:Nat):Rat)*N⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ N0
    rw [scale,Rat.mul_assoc,divN,Rat.mul_one,pm,Rat.natCast_add]
    have h:=X.1
    grind only
  have reverse (x : V) : ((lo+extra:Nat):Rat)*N⁻¹+ε≤
        p*((Z.countP fun i=>raw i x):Rat)*N⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ N0
    rw [scale,Rat.mul_assoc,divN,Rat.mul_one,Rat.natCast_add]
    have r := Rat.mul_le_mul_of_nonneg_left (revZ x) pn0
    change p*((δ/2)*z)≤_ at r
    rw [show p*((δ/2)*z)=δ/2*(p*z) by grind only,pm] at r
    have δN : 0≤δ/2 := Rat.mul_nonneg (Rat.le_of_lt δ0) (by decide +kernel)
    have l := Rat.mul_le_mul_of_nonneg_left loq δN
    have more : (q:Rat)≤(q:Rat)+3*e := by grind only
    have lm := Rat.mul_le_mul_of_nonneg_left more δN
    have k : δ*P/8≤δ/2*((q:Rat)+3*e) := by
      simp only [Rat.div_def] at *
      grind only
    have upper := X.2
    have ll := L0.2
    have h : (lo:Rat)+(extra:Rat)+e≤δ*P/8 := by
      simp only [Rat.div_def] at *
      grind only
    exact Rat.le_trans h (Rat.le_trans k r)
  have degree (i : Fin m) (hi : i∈OddActual.anchored I o∨i∈Z) :
      Q≤(PathMenu.eligible (k:=0) I.residual (fun _=>raw i) 0 [o]).length ∧
      ((1-2*γ)*P)*w i≤((PathMenu.eligible (k:=0) I.residual (fun _=>raw i) 0 [o]).length:Rat) := by
    have test := deg i hi
    have pos : 0<1-2*γ := by simp only [Rat.div_def] at *;grind only
    have bd := Rat.mul_le_mul_of_nonneg_left (weights i) (Rat.mul_nonneg (Rat.le_of_lt pos) pN0)
    have eR : 1≤δ*P/1000 := Rat.le_trans L eEq
    have L : δ*P/2+1≤((1-2*γ)*P)*δ := by
      have s := Rat.mul_le_mul_of_nonneg_right γP (Rat.le_of_lt δ0)
      simp only [Rat.div_def] at *
      grind only
    exact ⟨Rat.natCast_le_natCast.mp (Rat.le_trans (Rat.le_of_lt Q0.2) (Rat.le_trans L (Rat.le_trans bd test))),test⟩
  have reserve : 2*N≤(γ*P)*δ*(δ*((Q+1:Nat):Rat)) := by
    have Npos : 0≤N := Rat.le_of_lt N0
    have e := Rat.mul_le_mul_of_nonneg_right abundance Npos
    change 4*N≤(γ*(δ^3*d^2)*N)*N at e
    have q' : δ*P/2≤((Q+1:Nat):Rat) := by
      rw [Rat.natCast_add,Rat.natCast_ofNat]
      have q0 := Q0.1
      grind only
    have K0 : 0≤(γ*P)*δ := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt γ0) pN0) (Rat.le_of_lt δ0)
    have q := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left q' (Rat.le_of_lt δ0)) K0
    have H : 2*N≤(γ*P)*δ*(δ*(δ*P/2)) := by
      unfold P; simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def] at *;grind only
    exact Rat.le_trans H q
  have cut : ((n-2*lo:Nat):Rat)≤(1-9*γ)*P := by
    by_cases h : 2*lo≤n
    · have eq' := congrArg (fun k : Nat=>(k:Rat)) (Nat.sub_add_cancel h)
      simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at eq' 
      change ((n-2*lo:Nat):Rat)+2*(lo:Rat)=(n:Rat) at eq' 
      have δP := L0.1
      have H : γ*P=δ*P/1000 := by unfold γ hallGamma; simp only [Rat.div_def];grind only
      simp only [Rat.div_def] at *
      grind only
    · rw [show n-2*lo=0 by omega,Rat.natCast_ofNat]
      exact Rat.mul_nonneg (by grind only) pN0
  have many : hostOrder b+1≤(hostOrder b)^2 := by
    rw [Nat.pow_two]
    have p := Nat.mul_le_mul_right (hostOrder b) n2
    omega
  exact ⟨⟨budget,room,Z,zd,free,2,extra,p,ε,e0,⟨pn0,pn1⟩,card,many,draw,low,high,
    lo,Q,reverse,w,δ,γ,P,δ0,γ0,gr,P0,weights,degree,pairs,reserve,cut⟩,rfl⟩

end BHPT.PathCase.StageG.CPanel
