module
public import BHPT.AtomBulkFinishScale

@[expose] public section

/-! Explicit inverse-cubic matching scale, uniform over the graph and
the whole list of rows. The bound uses only the displayed natural
and rational arguments, and is total even outside the validity range. -/
namespace BHPT.Nibble
open Binary Coins

def matchingCutoff (B D K : Nat) (C Ucap Tcap Pair η : Rat) : Nat :=
  let F := finalWidth B D C
  let L := matchingNat ((8*(1+F*Ucap))/η)
  let k := matchingNat ((8*(1+Tcap*energyConstant B C)*(L:Rat))/η)
  let lam := (k:Rat)⁻¹
  let s := 1-lam*(1+lam)
  let J := L*k
  let qmin := residualTime s B J
  let zr := (lam*qmin)/(2*((J:Rat)+1))
  let zu := η/(8*(1+F)*(J:Rat))
  let zt := η/(16*(J:Rat))
  let R₀ := 2*(1-s)
  let R₁ := 1-s
  let W := mixedWidth B D C
  let Arow := 2*C*Pair
  let X := (B:Rat)*Arow
  let Y := (B:Rat)*R₀*Arow*(((B-1:Nat):Rat)*(2*C))
  let Z := (B:Rat)*R₀*Ucap
  let M₀ := W*W*(Ucap*(R₁+1))
  let M₁ := W*W*(Ucap*(B:Rat)*R₁)
  let A := 1+X+Y+(B:Rat)+Z+W+M₀+M₁
  let markCoeff := lam/qmin*Pair
  let biasCoeff := 2*C*(((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)*markCoeff)
  matchingSizeCut K zr A + matchingSizeCut K zu A + matchingSizeCut K zt A +
    matchingLogCut (markCoeff/(lam*lam)) + matchingLogCut (biasCoeff/zr)

theorem fractional_matching_at_cutoff (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    ∀ N≥matchingCutoff B D K C Ucap Tcap Pair η, ∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length=B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+2*L.length≤N^K →
      ∃ S : State G, S.matching.Nodup ∧ ∀ t∈L,
        Box (actualTest S (T t)-referenceTest (T t)) (η*(N:Rat)) := by
  have C0 : 0≤C := by grind
  have B0 : 0≤(B:Rat) := Rat.natCast_nonneg
  have C2 : 0≤2*C := Rat.mul_nonneg (by decide) C0
  have Bm0 : 0≤((B-1:Nat):Rat) := Rat.natCast_nonneg
  let P := matchingSchedule B D C Ucap Tcap η C0 U0 T0 η0
  let qmin := residualTime P.surv B P.J
  let R₀ := 2*(1-P.surv)
  let R₁ := 1-P.surv
  let W := mixedWidth B D C
  let Arow := 2*C*Pair
  let EV := energyConstant B C
  let fn := finalWidth B D C
  have W0 : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
    (Rat.pow_nonneg C0)) Rat.natCast_nonneg) Rat.natCast_nonneg
  have fn0 : 0≤fn := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg C0)) Rat.natCast_nonneg
  have AR0 : 0≤Arow := Rat.mul_nonneg C2 Pair0
  have R₁0 : 0≤R₁ := by have h := P.surv1; dsimp [R₁]; grind
  have R₀0 : 0≤R₀ := Rat.mul_nonneg (by decide) R₁0
  have q0 : 0<qmin := Rat.pow_pos P.surv0
  have lam0 := Rat.le_of_lt P.lam0
  have EE := energy_nonneg B C C0
  let X := (B:Rat)*Arow
  let Y := (B:Rat)*R₀*Arow*(((B-1:Nat):Rat)*(2*C))
  let Z := (B:Rat)*R₀*Ucap
  let M₀ := W*W*(Ucap*(R₁+1))
  let M₁ := W*W*(Ucap*(B:Rat)*R₁)
  have X0 : 0≤X := Rat.mul_nonneg B0 AR0
  have Y0 : 0≤Y := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg B0 R₀0) AR0)
    (Rat.mul_nonneg Bm0 C2)
  have Z0 : 0≤Z := Rat.mul_nonneg (Rat.mul_nonneg B0 R₀0) U0
  have M00 : 0≤M₀ := Rat.mul_nonneg (Rat.mul_nonneg W0 W0)
    (Rat.mul_nonneg U0 (Rat.add_nonneg R₁0 (by decide : (0:Rat)≤1)))
  have M10 : 0≤M₁ := Rat.mul_nonneg (Rat.mul_nonneg W0 W0) (Rat.mul_nonneg (Rat.mul_nonneg U0 B0) R₁0)
  let A := 1+X+Y+(B:Rat)+Z+W+M₀+M₁
  have A1 : 1≤A := by dsimp [A]; grind
  have ax : X≤A := by dsimp [A]; grind
  have ay : Y≤A := by dsimp [A]; grind
  have ab : (B:Rat)≤A := by dsimp [A]; grind
  have az : Z≤A := by dsimp [A]; grind
  have aw : W≤A := by dsimp [A]; grind
  have am0 : M₀≤A := by dsimp [A]; grind
  have am1 : M₁≤A := by dsimp [A]; grind
  let markCoeff := P.lam/qmin*Pair
  have mc0 : 0≤markCoeff := Rat.mul_nonneg (Rat.mul_nonneg lam0 (Rat.le_of_lt (Rat.inv_pos.mpr q0))) Pair0
  let biasCoeff := 2*C*(((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)*markCoeff)
  have bc0 : 0≤biasCoeff := Rat.mul_nonneg C2
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Bm0 Bm0) Bm0) mc0)
  have l2p := Rat.mul_pos P.lam0 P.lam0
  let Nr := matchingSizeCut K P.rowNoise A
  let Nu := matchingSizeCut K P.supportNoise A
  let Nt := matchingSizeCut K P.mixedNoise A
  let Np := matchingLogCut (markCoeff/(P.lam*P.lam))
  let Nb := matchingLogCut (biasCoeff/P.rowNoise)
  have fr : ∀ N≥Nr,SizeReady N K P.rowNoise A := matchingSizeCut_spec _ _ _
  have fu : ∀ N≥Nu,SizeReady N K P.supportNoise A := matchingSizeCut_spec _ _ _
  have ft : ∀ N≥Nt,SizeReady N K P.mixedNoise A := matchingSizeCut_spec _ _ _
  have fp : ∀ N≥Np,16≤N.log2 ∧ markCoeff/(N.log2:Rat)^3≤P.lam*P.lam :=
    matchingLogCut_cube _ _ mc0 l2p
  have fb : ∀ N≥Nb,16≤N.log2 ∧ biasCoeff/(N.log2:Rat)^3≤P.rowNoise :=
    matchingLogCut_cube _ _ bc0 P.r0
  let H := Nr+Nu+Nt+Np+Nb
  intro N Nbig ι v m G a L T U rank data weight degree pairs sizes many
  change H≤N at Nbig
  have sr := fr N (by dsimp [H] at Nbig; omega)
  have su := fu N (by dsimp [H] at Nbig; omega)
  have st := ft N (by dsimp [H] at Nbig; omega)
  obtain ⟨b16,marksmall⟩ := fp N (by dsimp [H] at Nbig; omega)
  obtain ⟨_,biassmall⟩ := fb N (by dsimp [H] at Nbig; omega)
  have N2 : 2≤N := by have n := Nat.log2_le_self N; omega
  have N0 : 0≤(N:Rat) := Rat.natCast_nonneg
  let h := (N.log2:Rat)
  have hp : 0<h := Rat.natCast_pos.mpr (show 0<N.log2 by omega)
  have h3 := Rat.pow_pos (n := 3) hp
  have r3 := Rat.le_of_lt (Rat.inv_pos.mpr h3)
  let p := Pair/h^3
  have p0 : 0≤p := Rat.mul_nonneg Pair0 r3
  let δ := P.rowNoise+P.rowNoise
  let tBias := Tcap*EV*P.lam*P.lam*(N:Rat)
  have uNoise0 : 0≤P.supportNoise*(N:Rat) := Rat.mul_nonneg (Rat.le_of_lt P.u0) N0
  have e0 : 0≤δ := Rat.add_nonneg (Rat.le_of_lt P.r0) (Rat.le_of_lt P.r0)
  have ready : ∀ j<P.J,∀ S : State G,RowsStable S (fractionRows G a L T) P.surv B j δ →
      Nonempty (AtRound S B P.surv ι (fractionRows G a L T) L T U N K P.rowNoise
        (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise tBias) := by
    intro j hj S inv
    let q := residualTime P.surv B j
    have qle : qmin≤q := residual_lower B j P.J (by omega) P.surv P.surv0 P.surv1
    have decline := div_le_of_denominator lam0 q0 qle
    have pairMark : (P.lam/q)*p≤markCoeff/h^3 := by
      have h' := Rat.mul_le_mul_of_nonneg_right decline p0
      dsimp [markCoeff,p] at h' ⊢
      simp only [Rat.div_def] at h' ⊢
      grind
    have ph := Rat.le_trans pairMark marksmall
    apply calibrated_round_from_fractional G S a B D N K j B1 rank L T U C
      P.surv P.lam P.lam P.lam p δ A P.rowNoise P.supportNoise P.mixedNoise P.rowNoise tBias
      C1 P.surv0 P.surv1 lam0 lam0 lam0 p0 A1 P.r0 P.u0 P.t0 P.survEq data weight degree pairs
      (P.rowBudget j (by omega)) (P.rowBudget j (by omega)) inv sr su st ?_ ?_ ab ?_ aw ?_ ?_ ?_ ?_ many
    · have g := Rat.mul_le_mul_of_nonneg_right ax r3
      change (B:Rat)*(2*C*p)≤A/h^3
      dsimp [X,Arow,p] at g ⊢
      simp only [Rat.div_def]
      grind
    · have g := Rat.mul_le_mul_of_nonneg_right ay r3
      change (B:Rat)*R₀*(2*C*p)*(((B-1:Nat):Rat)*(2*C))≤A/h^3
      dsimp [Y,Arow,p] at g ⊢
      simp only [Rat.div_def]
      grind
    · intro t ht
      have g := Rat.mul_le_mul_of_nonneg_left (sizes t ht).2 (Rat.mul_nonneg B0 R₀0)
      have h' := Rat.mul_le_mul_of_nonneg_right az N0
      change (B:Rat)*R₀*((U t).length:Rat)≤A*(N:Rat)
      dsimp [Z] at h'
      grind
    · intro t ht
      have g := Rat.mul_le_mul_of_nonneg_left (sizes t ht).2
        (Rat.mul_nonneg (Rat.mul_nonneg W0 W0) (Rat.add_nonneg R₁0 (by decide : (0:Rat)≤1)))
      have h' := Rat.mul_le_mul_of_nonneg_right am0 N0
      change W*W*(((U t).length:Rat)*(R₁+1))≤A*(N:Rat)
      dsimp [M₀] at h'
      grind
    · intro t ht
      have g := Rat.mul_le_mul_of_nonneg_left (sizes t ht).2
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg W0 W0) B0) R₁0)
      have h' := Rat.mul_le_mul_of_nonneg_right am1 N0
      change W*W*(((U t).length:Rat)*(B:Rat)*R₁)≤A*(N:Rat)
      dsimp [M₁] at h'
      grind
    · have k0 : 0≤2*C*(((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)) :=
        Rat.mul_nonneg C2 (Rat.mul_nonneg (Rat.mul_nonneg Bm0 Bm0) Bm0)
      have g := Rat.mul_le_mul_of_nonneg_left pairMark k0
      change 2*C*(((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)*((P.lam/q)*p))≤P.rowNoise
      dsimp [biasCoeff] at biassmall
      simp only [Rat.div_def] at g biassmall
      grind
    · intro t ht
      have e := drift_quadratic B C P.surv P.lam ((P.lam/q)*p) C0 P.surv1 lam0 P.lam1 ph P.survEq
      have m := Rat.mul_le_mul_of_nonneg_left e (Rat.natCast_nonneg : 0≤((T t).length:Rat))
      have n := Rat.mul_le_mul_of_nonneg_right (sizes t ht).1
        (Rat.mul_nonneg (Rat.mul_nonneg EE lam0) lam0)
      dsimp [tBias,EV] at m n ⊢
      grind
  obtain ⟨S,nd,ok⟩ := matching_from_calibrated_rounds G P.J B D N K B1 N2 rank
    (fractionRows G a L T) L T U C P.surv P.rowNoise (P.supportNoise*(N:Rat))
    (2*(P.mixedNoise*(N:Rat))) P.rowNoise tBias C1 P.surv0 P.surv1 uNoise0 e0
    (fun j hj t ht => (data.shape j hj t ht).1) data.boxed data.covers
    (fun j hj x _ => data.degree j hj x) ready
  refine ⟨S,nd,?_⟩
  intro t ht
  let j := (P.J:Rat)
  let z := P.surv^P.J
  let u := ((U t).length:Rat)
  let d := j*(2*P.mixedNoise+Tcap*EV*P.lam*P.lam)+fn*j*P.supportNoise
  have cost := Rat.mul_le_mul_of_nonneg_right P.totalBudget N0
  change (j*(2*P.mixedNoise+Tcap*EV*P.lam*P.lam)+fn*(z*Ucap+j*P.supportNoise))*(N:Rat)≤_ at cost
  have act : fn*z*u≤fn*z*(Ucap*(N:Rat)) :=
    Rat.mul_le_mul_of_nonneg_left (sizes t ht).2 (Rat.mul_nonneg fn0 (Rat.pow_nonneg (Rat.le_of_lt P.surv0)))
  have g : d*(N:Rat)+fn*z*(Ucap*(N:Rat))≤η*(N:Rat) := by
    have eq : d*(N:Rat)+fn*z*(Ucap*(N:Rat)) =
      (j*(2*P.mixedNoise+Tcap*EV*P.lam*P.lam)+fn*(z*Ucap+j*P.supportNoise))*(N:Rat) := by
      dsimp [d]
      grind
    rwa [eq]
  apply (ok t ht).weaken
  change j*(2*(P.mixedNoise*(N:Rat))+tBias)+fn*(z*u+j*(P.supportNoise*(N:Rat)))≤η*(N:Rat)
  have e : j*(2*(P.mixedNoise*(N:Rat))+tBias)+fn*(z*u+j*(P.supportNoise*(N:Rat))) =
    d*(N:Rat)+fn*z*u := by
    change _ = _
    have e' : tBias=Tcap*EV*P.lam*P.lam*(N:Rat) := rfl
    rw [e']
    change _ = (j*(2*P.mixedNoise+Tcap*EV*P.lam*P.lam)+fn*j*P.supportNoise)*(N:Rat)+fn*z*u
    grind
  rw [e]
  exact Rat.le_trans (Rat.add_le_add_left.mpr act) g


theorem bounded_rank_matching_at_cutoff (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    ∀ N≥matchingCutoff B D K C Ucap Tcap Pair η,∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length≤B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e ∧ a e≤1 ∧ a e≤Pair/(N.log2:Rat)^3) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+m*B+2*L.length≤N^K →
      ∃ S : State G,S.matching.Nodup ∧ ∀ t∈L,Box (actualTest S (T t)-referenceTest (T t)) (η*(N:Rat)) := by
  have H := fractional_matching_at_cutoff B D K B1 C Ucap Tcap Pair η C1 U0 T0 Pair0 η0
  intro N Nbig ι v m G a L T U cap given weights rows pairs sizes many
  let G' := padRank G B
  let T' j := liftTest B (T j)
  let U' j := (U j).map (oldSite m B)
  have l0 : 0≤(N.log2:Rat)^3 := Rat.pow_nonneg Rat.natCast_nonneg
  have ip : 0≤((N.log2:Rat)^3)⁻¹ := by
    by_cases h : (N.log2:Rat)^3=0
    · rw [h,Rat.inv_zero]; exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne l0 (fun e => h e.symm)))
  have p0 : 0≤Pair/(N.log2:Rat)^3 := Rat.mul_nonneg Pair0 ip
  obtain ⟨S,nd,done⟩ := H N Nbig G' a L T' U' (pad_rank_exact G B cap)
    (lift_fractional_tests G B D C a L T U given) (fun e => (weights e).1)
    (padded_row_bound G B a rows (fun e => (weights e).2.1))
    (padded_pair_bound G B a _ p0 (fun e => (weights e).2.2) pairs)
    (fun j hj => by simpa only [T',U',liftTest,List.length_map] using sizes j hj)
    (by simpa only [G',T',pad_rows_count] using many)
  refine ⟨projectPad G B S,nd,?_⟩
  intro t ht
  have h := done t ht
  change Box (actualTest S (liftTest B (T t))-referenceTest (liftTest B (T t))) _ at h
  rwa [lift_test_actual,lift_test_reference] at h

end BHPT.Nibble
