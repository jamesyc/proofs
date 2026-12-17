module
public import BHPT.PathCReceiptPack

@[expose] public section

/-! Relate the physical Stage C loss bill to the paper's C0 bound and
turn fixed lower rates into scalar F reservation inequalities. -/
namespace BHPT.PathCase.StageG.CPanel

/-- T is an integral upper proxy for the occurrence and permutation
scales, e.g. the floor of the paper's N^.9 with its +1 guard. The raw
measurement tolerance is not hidden in C0's physical bill. -/
theorem prices_from_C0 {N D T r : Nat} {Γ bstar ξBase ξ z : Rat}
    (C0 : ((10000*(D+1)*(T+1):Nat):Rat) < Γ*bstar*(N:Rat)/100)
    (rPlus : r≤T+1) (zPlus : z≤((T+1:Nat):Rat)) (base0 : 0≤ξBase)
    (width : ξ≤ξBase+Γ*bstar*(N:Rat)/100) :
    TransportPrices r ξ z (ξBase+Γ*bstar*(N:Rat)/100) := by
  have cT : T+1≤10000*(D+1)*(T+1) := by
    have d : 10000*1≤10000*(D+1) := Nat.mul_le_mul_left _ (by omega)
    have m := Nat.mul_le_mul_right (T+1) d
    exact Nat.le_trans (by omega) m
  have cT' := Rat.natCast_le_natCast.mpr cT
  have rc := Rat.natCast_le_natCast.mpr rPlus
  have o : (1:Rat)≤((T+1:Nat):Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le T))
  have lim := Rat.le_trans cT' (Rat.le_of_lt C0)
  constructor <;> grind only

def reserveRate (u₀ d₀ α τ : Rat) : Rat := u₀*d₀^2*α^2*τ^2/16

/-- Fixed h,l choices suffice once normalized debits obey the displayed
floors. Increase h until 8 ≤ ρ*h, and l until 2 ≤ l*u₀². -/
theorem LongSlack.from_rates {b g h l : Nat} {u₀ d₀ α τ Δ ΔD e : Rat}
    (b1 : 1≤b) (u0 : 0≤u₀) (d : 0≤d₀ ∧ d₀≤1) (a : 0≤α ∧ α≤1) (t : 0≤τ ∧ τ≤1)
    (w : e≤u₀*d₀^2*(hostOrder b:Rat)/8)
    (eD : ΔD≤u₀*d₀^2*α^2/16)
    (eE : Δ≤reserveRate u₀ d₀ α τ/2)
    (hc : (8:Rat)≤reserveRate u₀ d₀ α τ*(h:Rat))
    (ge : e≤u₀*u₀*(g:Rat)/2)
    (lc : (2:Rat)≤(l:Rat)*u₀*u₀) :
    LongSlack b g h l u₀ d₀ α τ Δ ΔD e := by
  let N := (hostOrder b:Rat)
  let A := u₀*d₀^2
  let B := A*α^2
  let C := B*τ^2
  let ρ := reserveRate u₀ d₀ α τ
  have N0 : 0≤N := Rat.natCast_nonneg
  have uN : N≤4*(b:Rat) := by
    have h : hostOrder b ≤ 4*b := by unfold hostOrder; omega
    simpa only [N,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h
  have A0 : 0≤A := Rat.mul_nonneg u0 (Rat.pow_nonneg d.1)
  have B0 : 0≤B := Rat.mul_nonneg A0 (Rat.pow_nonneg a.1)
  have C0 : 0≤C := Rat.mul_nonneg B0 (Rat.pow_nonneg t.1)
  have ρ0 : 0≤ρ := by
    change 0≤C/16
    rw [Rat.div_def]
    exact Rat.mul_nonneg C0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  refine ⟨u0,d.1,d.2,a,t,?_,?_,?_,ge,?_⟩
  · have x := Rat.mul_le_mul_of_nonneg_left uN A0
    have y := Rat.mul_le_mul_of_nonneg_right x
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<8)))
    change e≤A*N/8 at w
    have eq : A*(4*(b:Rat))*8⁻¹=u₀*(b:Rat)*d₀^2/2 := by
      simp only [A,Rat.div_def]
      grind
    rw [eq] at y
    exact Rat.le_trans w y
  · have x := Rat.mul_le_mul_of_nonneg_left uN B0
    have y := Rat.mul_le_mul_of_nonneg_right x
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<16)))
    have l := Rat.mul_le_mul_of_nonneg_right eD N0
    have eleft : B/16*N=B*N*16⁻¹ := by simp only [Rat.div_def]; grind only
    have eright : B*(4*(b:Rat))*16⁻¹=u₀*(b:Rat)*d₀^2*α^2/4 := by
      simp only [B,A,Rat.div_def]
      grind
    rw [eright] at y
    change ΔD*N≤B/16*N at l
    rw [eleft] at l
    exact Rat.le_trans l y
  · let p := ((hostOrder b/h : Nat):Rat)
    have p0 : 0≤p := Rat.natCast_nonneg
    have cap : p*(h:Rat)≤N := by
      have k := Nat.div_mul_le_self (hostOrder b) h
      simpa only [p,N,Rat.natCast_mul] using Rat.natCast_le_natCast.mpr k
    have a := Rat.mul_le_mul_of_nonneg_right hc p0
    have b' := Rat.mul_le_mul_of_nonneg_left cap ρ0
    have x : 8*p≤ρ*N := by
      have ee : ρ*(h:Rat)*p=ρ*(p*(h:Rat)) := by grind only
      rw [ee] at a
      exact Rat.le_trans a b'
    have y := Rat.mul_le_mul_of_nonneg_right eE N0
    change Δ*N≤ρ/2*N at y
    have hh : ρ/2*N+ρ/2*N=ρ*N := by
      have eq : ρ/2+ρ/2=ρ := by
        simp only [Rat.div_def]
        grind
      rw [←Rat.add_mul,eq]
    have z : 4*p≤ρ/2*N := by grind only
    have kept := Rat.mul_le_mul_of_nonneg_left uN C0
    have kee := Rat.mul_le_mul_of_nonneg_right kept
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<16)))
    have lft : C*N*16⁻¹=ρ*N := by
      change C*N*16⁻¹=(C/16)*N
      simp only [Rat.div_def]
      grind only
    have rgt : C*(4*(b:Rat))*16⁻¹=u₀*(b:Rat)*d₀^2*α^2*τ^2/4 := by
      simp only [C,B,A,Rat.div_def]
      grind
    rw [lft,rgt] at kee
    change ((4*(hostOrder b/h):Nat):Rat)+Δ*N≤_
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    change 4*p+Δ*N≤_
    grind only
  · have p := Rat.mul_le_mul_of_nonneg_right lc (Rat.natCast_nonneg (a:=g))
    have eq : (l:Rat)*(u₀*u₀*(g:Rat)/2) = ((l:Rat)*u₀*u₀*(g:Rat))*2⁻¹ := by
      simp only [Rat.div_def]
      grind only
    rw [eq]
    have s := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
    have k : 2*(g:Rat)*2⁻¹=(g:Rat) := by grind
    rwa [k] at s

/-- The existing fixed opening choices h and l also fit if the two
lower-rate tests hold. These are direct tests on the executable
scalars, not a silent option to change h after G is built. -/
theorem orders_rate_fit {c d k : Nat} (U : Orders c d k)
    {u₀ d₀ α τ : Rat}
    (free : 1≤(2*(U.u:Rat))*u₀)
    (trail : 16≤(8*(U.v:Rat)*(U.w:Rat))*(d₀*α*τ)) :
    8≤reserveRate u₀ d₀ α τ*(U.h:Rat) ∧ 2≤(U.l:Rat)*u₀*u₀ := by
  let A := (2*(U.u:Rat))*u₀
  let Z := (8*(U.v:Rat)*(U.w:Rat))*(d₀*α*τ)
  have A0 : 0≤A := by change 1≤A at free; grind only
  have Z0 : 0≤Z := by change 16≤Z at trail; grind only
  have sq := Rat.mul_le_mul_of_nonneg_right trail Z0
  have lo := Rat.mul_le_mul_of_nonneg_left trail (by decide : (0:Rat)≤16)
  have hi := Rat.mul_le_mul_of_nonneg_right free (Rat.mul_nonneg Z0 Z0)
  have p : (256:Rat)≤A*(Z*Z) := by change 16≤Z at trail; grind only
  have q := Rat.mul_le_mul_of_nonneg_right free A0
  have w : (1:Rat)≤A*A := by change 1≤A at free; grind only
  have hval : reserveRate u₀ d₀ α τ*(U.h:Rat)=A*(Z*Z)/16 := by
    unfold reserveRate Orders.h menuInv
    simp only [A,Z,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def]
    grind only
  have lval : (U.l:Rat)*u₀*u₀=2*(A*A) := by
    unfold Orders.l commonInv
    simp only [A,Rat.natCast_mul,Rat.natCast_ofNat]
    grind only
  rw [hval,lval]
  constructor
  · have x := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<16)))
    have num : (256:Rat)*16⁻¹=16 := by grind
    rw [num] at x
    change 16≤A*(Z*Z)/16 at x
    exact Rat.le_trans (by decide) x
  · have t := Rat.mul_le_mul_of_nonneg_left w (by decide : (0:Rat)≤2)
    rwa [Rat.mul_one] at t

end BHPT.PathCase.StageG.CPanel
