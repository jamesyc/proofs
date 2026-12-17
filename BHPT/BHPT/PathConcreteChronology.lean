module
public import BHPT.AtomBulkFinishCutoff
public import BHPT.NibbleUniformMatching
public import BHPT.PathCaseMultiplicityMetered

@[expose] public section

/-! Fixed-schedule chronological matching at an explicit cutoff.
The pre-sampled calibrated weights survive private rank padding without
replacing the ordinary phase by an existential matching witness. -/
namespace BHPT.Nibble
open Binary Coins
theorem uniform_fractional_ready_at (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    let P := matchingSchedule B D C Ucap Tcap η (Rat.le_trans (by decide : (0:Rat)≤1) C1) U0 T0 η0
    ∀ N≥matchingCutoff B D K C Ucap Tcap Pair η, ∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length=B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+2*L.length≤N^K →
      2≤N ∧ ∀ j<P.J,∀ S : State G,
        RowsStable S (fractionRows G a L T) P.surv B j (P.rowNoise+P.rowNoise) →
        ∃ A : AtRound S B P.surv ι (fractionRows G a L T) L T U N K P.rowNoise
          (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise
          (Tcap*energyConstant B C*P.lam*P.lam*(N:Rat)),
          A.mark=calibratedMark S a P.lam (residualTime P.surv B j) := by
  have C0 : 0≤C := by grind
  have B0 : 0≤(B:Rat) := Rat.natCast_nonneg
  have C2 : 0≤2*C := Rat.mul_nonneg (by decide) C0
  have Bm0 : 0≤((B-1:Nat):Rat) := Rat.natCast_nonneg
  intro P
  let qmin := residualTime P.surv B P.J
  let R₀ := 2*(1-P.surv)
  let R₁ := 1-P.surv
  let W := mixedWidth B D C
  let Arow := 2*C*Pair
  let EV := energyConstant B C
  have W0 : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
    (Rat.pow_nonneg C0)) Rat.natCast_nonneg) Rat.natCast_nonneg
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
  refine ⟨N2,?_⟩
  change ∀ j<P.J,∀ S : State G,RowsStable S (fractionRows G a L T) P.surv B j δ →
    ∃ A : AtRound S B P.surv ι (fractionRows G a L T) L T U N K P.rowNoise
      (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise tBias,
      A.mark=calibratedMark S a P.lam (residualTime P.surv B j)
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
  apply calibrated_round_from_fractional_exact G S a B D N K j B1 rank L T U C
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

end BHPT.Nibble

namespace BHPT.PathCase
open Coins Nibble Binary

/-- The physical ordinary probability law exists at the same large-order
cutoff and with the same scalar budgets as the legacy matching theorem.
The original fractional weights remain visible in the witness. -/
theorem uniform_original_history_at (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    let P := matchingSchedule B D C Ucap Tcap η (Rat.le_trans (by decide : (0:Rat)≤1) C1) U0 T0 η0
    ∀ N≥matchingCutoff B D K C Ucap Tcap Pair η,
    ∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length=B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+2*L.length≤N^K →
      ∃ A : CalibratedHistorySpec G P.J B N K (fractionRows G a L T) L T U P.surv P.lam
        P.rowNoise (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise
        (Tcap*energyConstant B C*P.lam*P.lam*(N:Rat)),
        A.weight=a := by
  intro P
  have h := uniform_fractional_ready_at B D K B1 C Ucap Tcap Pair η C1 U0 T0 Pair0 η0
  intro N Nbig ι v m G a L T U rank data nonneg unit pair linear many
  obtain ⟨N2,proof⟩ := h N Nbig G a L T U rank data nonneg unit pair linear many
  have r0 := Rat.le_of_lt P.r0
  exact ⟨⟨B1,N2,rank,P.surv0,P.surv1,Rat.add_nonneg r0 r0,a,
    fun i S inv=>proof i.val i.isLt S inv⟩,rfl⟩

end BHPT.PathCase

namespace BHPT.PathCase
open Coins Nibble Binary

/-- The actual dated run uses the same private padding and the same
public assignment coordinates as the bounded-rank bulk theorem. -/
theorem padded_uniform_history_at (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    let P := matchingSchedule B D C Ucap Tcap η (Rat.le_trans (by decide : (0:Rat)≤1) C1) U0 T0 η0
    ∀ N≥matchingCutoff B D K C Ucap Tcap Pair η,
    ∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length≤B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e ∧ a e≤1 ∧ a e≤Pair/(N.log2:Rat)^3) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+m*B+2*L.length≤N^K →
      let G' := padRank G B
      let T' i := liftTest B (T i)
      let U' i := (U i).map (oldSite m B)
      ∃ A : CalibratedHistorySpec G' P.J B N K (fractionRows G' a L T') L T' U' P.surv P.lam
        P.rowNoise (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise
        (Tcap*energyConstant B C*P.lam*P.lam*(N:Rat)),
        A.weight=a := by
  intro P
  have go := uniform_original_history_at B D K B1 C Ucap Tcap Pair η C1 U0 T0 Pair0 η0
  intro N Nbig ι v m G a L T U rank tests weights degrees pairs sizes many
  let G' := padRank G B
  let T' j := liftTest B (T j)
  let U' j := (U j).map (oldSite m B)
  have l0 : 0≤(N.log2:Rat)^3 := Rat.pow_nonneg Rat.natCast_nonneg
  have ip : 0≤((N.log2:Rat)^3)⁻¹ := by
    by_cases h : (N.log2:Rat)^3=0
    · rw [h,Rat.inv_zero]; exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne l0 (fun e=>h e.symm)))
  have p0 : 0≤Pair/(N.log2:Rat)^3 := Rat.mul_nonneg Pair0 ip
  exact go N Nbig G' a L T' U' (pad_rank_exact G B rank)
    (lift_fractional_tests G B D C a L T U tests) (fun e=>(weights e).1)
    (padded_row_bound G B a degrees (fun e=>(weights e).2.1))
    (padded_pair_bound G B a _ p0 (fun e=>(weights e).2.2) pairs)
    (fun t ht=>by simpa only [T',U',liftTest,List.length_map] using sizes t ht)
    (by simpa only [G',T',pad_rows_count] using many)

end BHPT.PathCase

namespace BHPT.AtomPrep
open Coins Nibble Binary PathCase

theorem chronological_watch_ready_at (K power : Nat) (P Q C η : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (C1 : 1≤C) (η0 : 0<η) :
    let Br := 2*K+2
    let Sched := matchingSchedule Br 1 C Q Q η (Rat.le_trans (by decide : (0:Rat)≤1) C1) Q0 Q0 η0
    ∀ v≥matchingCutoff Br 1 power C Q Q P η,
    ∀ {g j : Nat} (S : Fin j→AtomTemplate v g) (T : List (AtomChoice S))
      (w : Fin T.length→Rat) (L : List (BulkWatch S))
      (_nonnegative : ∀ e,0≤w e) (_stock : ∀ i,0<atomRawMass T i w)
      (_rank : ∀ i,(S i).free≤K)
      (_individual : ∀ f,normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g,(count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_bound : ∀ W∈L,W.bounded C) (_width : ∀ W∈L,(W.sites.length:Rat)≤Q*(v:Rat))
      (_many : bulkDimension T (normalizedAtomWeight T w) K L≤v^power),
    let a := normalizedAtomWeight T w
    let G := atomChoiceHypergraph T
    let H := padRank G Br
    let I := bulkRows L
    let U := bulkSites S
    let τ := bulkTest T a
    let τ' := fun i=>liftTest Br (τ i)
    let U' := fun i=>(U i).map (oldSite T.length Br)
    FractionalTests G a Br 1 C (BulkIndex S) I τ U ∧
    (∀ f∈I,((U f).length:Rat)≤Q*(v:Rat)) ∧
    ∃ A : CalibratedHistorySpec H Sched.J Br v power (fractionRows H a I τ') I τ' U' Sched.surv Sched.lam
      Sched.rowNoise (Sched.supportNoise*(v:Rat)) (2*(Sched.mixedNoise*(v:Rat))) Sched.rowNoise
      (Q*energyConstant Br C*Sched.lam*Sched.lam*(v:Rat)), A.weight=a := by
  intro Br R
  have Br1 : 1≤Br := by dsimp [Br]; omega
  have ready := padded_uniform_history_at Br 1 power Br1 C Q Q P η C1 Q0 Q0 P0 η0
  intro v big g j S T w L w0 stock ranks individual degrees pairs size bound width many
  intro a G H' I U τ τ' U'
  have rank (f : Fin T.length) : (G.support f).length≤Br := by
    have o := T[f.val].2.footprint_rank T[f.val].1
    have d := ranks T[f.val].1
    exact Nat.le_trans o (by dsimp [Br]; omega)
  have sizes (i : BulkIndex S) (hi : i∈I) :
      ((τ i).length:Rat)≤Q*(v:Rat) ∧ ((U i).length:Rat)≤Q*(v:Rat) := by
    cases i with
    | inl i =>
      simpa only [τ,U,bulkTest,bulkSites,atomVacancyTest,atomDeficitSites,List.length_map,count]
        using And.intro (size i) (size i)
    | inr W =>
      have hw := width W (bulk_row_right hi)
      simpa only [τ,U,bulkTest,bulkSites,BulkWatch.test,List.length_map] using And.intro hw hw
  have cert := bulkCertificate T w w0 stock Br Br1 C C1 degrees L bound
  exact ⟨cert,(fun i hi=>(sizes i hi).2),
    ready v big G a I τ U rank cert
      (fun f=>⟨normalized_atom_weight_nonneg T w w0 stock f,
        candidate_weight_le_of_atom_stock T w w0 stock f,individual f⟩) degrees pairs sizes many⟩

end BHPT.AtomPrep

namespace BHPT.AtomPrep
open Coins Nibble Binary PathCase

def meteredSchedule (K : Nat) (C L ν ε : Rat)
    (C1 : 1≤C) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε) :
    RoundingSchedule (2*K+2) 1 C 2 2 (bulkTolerance (bulkHostFraction K L ν C ε)) :=
  let C0 : 0≤C := Rat.le_trans (by decide : (0:Rat)≤1) C1
  let η0 := (bulkHostFraction_spec K L ν C ε L0 ν0 C0 ε0).2.2.1
  matchingSchedule (2*K+2) 1 C 2 2 _ C0 (by decide) (by decide) η0

def meteredChronologyCutoff (K d : Nat) (D μ C L ν ε : Rat)
    (extra : Rat→Nat→Nat) (C1 : 1≤C) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε) : Nat :=
  let Br := 2*K+2
  let ρ := bulkHostFraction K L ν C ε
  let η := bulkTolerance ρ
  let P := meteredSchedule K C L ν ε C1 L0 ν0 ε0
  let H := matchingCutoff Br 1 (K+d+6) C 2 2 (bulkPairPrice K (D/μ)) η
  H+2^16+Br+bulkReserveFloor ρ+2*P.J+extra (P.lam/residualTime P.surv Br P.J) P.J

theorem metered_chronology_with_extra_at (K d : Nat) (D μ C L ν ε : Rat)
    (extra : Rat→Nat→Nat)
    (D0 : 0≤D/μ) (C1 : 1≤C) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε) :
    let Br := 2*K+2
    let Ucap : Rat := 2
    let ρ := bulkHostFraction K L ν C ε
    let η := bulkTolerance ρ
    let P := meteredSchedule K C L ν ε C1 L0 ν0 ε0
    ∀ v≥meteredChronologyCutoff K d D μ C L ν ε extra C1 L0 ν0 ε0, 2*P.J≤v ∧ extra (P.lam/residualTime P.surv Br P.J) P.J≤v ∧
    ∀ {g j t : Nat} {F : Fin j→AtomTemplate v g} {T : List (AtomChoice F)} {w : Fin T.length→Rat}
      (_cap : t*v.log2^3≤v) (_R : BulkPressures T w K t D μ)
      (W : List (BulkWatch F)) (_meter : ∀ i∈W,BulkMeter F C i) (_many : W.length≤v^d),
    let a := normalizedAtomWeight T w
    let G := atomChoiceHypergraph T
    let H := padRank G Br
    let I := bulkRows W
    let U := bulkSites F
    let τ := bulkTest T a
    let τ' := fun i=>liftTest Br (τ i)
    let U' := fun i=>(U i).map (oldSite T.length Br)
    let M := PinColor.copiesAt v ρ
    FractionalTests G a Br 1 C (BulkIndex F) I τ U ∧
    (∀ f∈I,((U f).length:Rat)≤Ucap*(v:Rat)) ∧
    (0<M ∧ η*(v:Rat)≤(M:Rat) ∧ (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat) ∧
      (M:Rat)*bulkOnePrice v K L ν ≤ 1/(100*((K:Rat)+1)) ∧
      (M:Rat)*(M:Rat)*bulkTwoPrice v K L ν ≤ 1/(100*((K:Rat)+1)) ∧
      η*(v:Rat)+((((K+3)*M:Nat):Rat)*C)≤ε*(v:Rat)) ∧
    ∃ A : CalibratedHistorySpec H P.J Br v (K+d+6) (fractionRows H a I τ') I τ' U' P.surv P.lam
      P.rowNoise (P.supportNoise*(v:Rat)) (2*(P.mixedNoise*(v:Rat))) P.rowNoise
      (Ucap*energyConstant Br C*P.lam*P.lam*(v:Rat)), A.weight=a := by
  intro Br Ucap ρ η P
  have C0 : 0≤C := by grind
  have η0 : 0<η := (bulkHostFraction_spec K L ν C ε L0 ν0 C0 ε0).2.2.1
  have ready := chronological_watch_ready_at K (K+d+6) (bulkPairPrice K (D/μ)) Ucap C η
    (bulkPairPrice.nonneg K D0) (by decide) C1 η0
  intro v big
  change matchingCutoff Br 1 (K+d+6) C 2 2 (bulkPairPrice K (D/μ)) η+
    2^16+Br+bulkReserveFloor ρ+2*P.J+extra (P.lam/residualTime P.surv Br P.J) P.J≤v at big
  refine ⟨by omega,by omega,?_⟩
  intro g j t F T w cap R W meter many
  intro a G G' I U τ τ' U' M
  have lg : 16≤v.log2 := (Nat.le_log2 (Nat.ne_of_gt R.order)).mpr (by omega)
  have pressure := bulk_price_small K t R.scale R.order lg cap
  have sizes := bulk_deficit_size T w R.nonnegative R.pos R.degree R.attached
  have jv := bulk_job_count F sizes
  have floorV : bulkReserveFloor ρ≤v := by omega
  have payments := bulkReserveFloor_spec K L ν C ε L0 ν0 C0 ε0 v g floorV R.guests
  have width (n : Nat) (le : n≤2*v) : (n:Rat)≤Ucap*(v:Rat) := by
    simpa only [Ucap,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr le
  have many' := bulk_dimension_bound d T R.nd a W (by omega) R.guests jv R.rank
    (by change Br≤v; omega) many
  have large : matchingCutoff Br 1 (K+d+6) C 2 2 (bulkPairPrice K (D/μ)) η≤v := by omega
  obtain ⟨cert,size,co⟩ := ready v large F T w W R.nonnegative R.pos R.rank
    (fun f=>Rat.le_trans (R.individual (fun a=>(R.attached a).1) f) pressure.1)
    R.degree (fun x y=>Rat.le_trans (R.pair x y) pressure.2)
    (fun i=>width _ (Nat.le_trans (sizes i) (by omega)))
    (fun W h=>(meter W h).bounded C0) (fun W h=>width _ ((meter W h).width R.guests)) many'
  exact ⟨cert,size,payments,co⟩

end BHPT.AtomPrep
