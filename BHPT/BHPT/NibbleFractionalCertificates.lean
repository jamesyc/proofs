module
public import BHPT.NibbleFractionRows

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

structure FractionalTests (G : Hypergraph v m) (a : Fin m→Rat) (B D : Nat) (C : Rat)
    (ι : Type) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)) where
  boxed : ∀ j∈L,∀ t∈T j,∀ f∈t,f.Boxed C
  initial : ∀ j∈L,∀ t∈T j,∀ f∈t,f.ref=originalObservation G a f
  shape : ∀ j∈L,∀ t∈T j,t.length≤B ∧ (t.map Factor.site).Nodup
  degree : ∀ j∈L,∀ x,count (T j) (fun t => hasSite t x)≤D
  covers : ∀ j∈L,∀ t∈T j,∀ f∈t,f.site∈U j
  nd : ∀ j∈L,(U j).Nodup

/-- The explicit scalar requirements for constructing a legal round
from original pair loads, linear-size tests, and the row invariant.
There are no unknown occupancy or conditional-probability assumptions
left in the resulting AtRound. -/
theorem calibrated_round_from_fractional_exact {ι : Type} (G : Hypergraph v m) (S : State G)
    (a : Fin m→Rat) (B D N K j : Nat) (_B1 : 1≤B) (rank : ∀ e,(G.support e).length=B)
    (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (C s lam β ξ pair err A zR zU zT rBias tBias : Rat)
    (C1 : 1≤C) (s0 : 0<s) (s1 : s≤1) (lam0 : 0≤lam) (β0 : 0≤β) (ξ0 : 0≤ξ)
    (pair0 : 0≤pair) (A1 : 1≤A) (r0 : 0<zR) (u0 : 0<zU) (t0 : 0<zT)
    (sd : 1-s=lam*(1+β))
    (data : FractionalTests G a B D C ι L T U)
    (wn : ∀ e,0≤a e) (d0 : ∀ x,rowStock (initial G) x a≤1)
    (paircap : ∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤pair)
    (driftβ : ((j:Rat)*err)/residualTime s B j≤β)
    (driftξ : ((j:Rat)*err)/residualTime s B j≤ξ)
    (inv : RowsStable S (fractionRows G a L T) s B j err)
    (scaleR : SizeReady N K zR A) (scaleU : SizeReady N K zU A) (scaleT : SizeReady N K zT A)
    (rowJump : (B:Rat)*(2*C*pair)≤A/(N.log2:Rat)^3)
    (rowVar : (B:Rat)*(2*(1-s))*(2*C*pair)*(((B-1:Nat):Rat)*(2*C))≤A/(N.log2:Rat)^3)
    (supportJump : (B:Rat)≤A)
    (supportVar : ∀ t∈L,(B:Rat)*(2*(1-s))*((U t).length:Rat)≤A*(N:Rat))
    (testJump : mixedWidth B D C≤A)
    (testVar₀ : ∀ t∈L,mixedWidth B D C*mixedWidth B D C*(((U t).length:Rat)*((1-s)+1))≤A*(N:Rat))
    (testVar₁ : ∀ t∈L,mixedWidth B D C*mixedWidth B D C*(((U t).length:Rat)*(B:Rat)*(1-s))≤A*(N:Rat))
    (rowBias : (2*C)*(((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)*
      ((lam/residualTime s B j)*pair))≤rBias)
    (testBias : ∀ t∈L,((T t).length:Rat)*driftAllowance B C
      (step_linear_loss B C s lam β ξ) (step_pair_loss s ((lam/residualTime s B j)*pair))≤tBias)
    (many : (fractionRows G a L T).length+2*L.length≤N^K) :
    ∃ R : AtRound S B s ι (fractionRows G a L T) L T U N K zR
      (zU*(N:Rat)) (2*(zT*(N:Rat))) rBias tBias, R.mark=calibratedMark S a lam (residualTime s B j) := by
  classical
  let R := fractionRows G a L T
  let q := residualTime s B j
  let p := calibratedMark S a lam q
  let b := (lam/q)*pair
  have C0 : 0≤C := by grind
  have C2 : 0≤2*C := Rat.mul_nonneg (by decide) C0
  have M0 : 0≤2*C*pair := Rat.mul_nonneg C2 pair0
  have A0 : 0≤A := by grind
  have qb : 0<q := Rat.pow_pos s0
  have bp : 0≤b := Rat.mul_nonneg (Rat.mul_nonneg lam0 (Rat.le_of_lt (Rat.inv_pos.mpr qb))) pair0
  have nn : 0<N := by have h := Nat.log2_le_self N; have h' := scaleR.1; omega
  have nz := Rat.natCast_pos.mpr nn
  have sR : 0≤1-s := by grind
  have sR2 : 0≤2*(1-s) := Rat.mul_nonneg (by decide) sR
  obtain ⟨legal,markcap⟩ := calibratedMark_legal S a lam q β s lam0 qb s0 sd wn
    (row_fraction_bound S a s s0 B j err β β0 driftβ d0 (fun x =>
      inv (x,a) (fractionRows_weight G a L T x)))
  have md := calibratedMark_dead S a lam q
  have pp x y : pairMass (List.finRange m) (addressIncidence S) p x y≤b :=
    calibratedMark_pair_cap S a lam q pair x y lam0 qb pair0 wn (paircap x y)
  have wBound r (hr : r∈R) := fractionRows_dominated G a L T C C1 wn data.boxed r hr
  have absBound r (hr : r∈R) : rowStock S r.1 (fun e => (r.2 e).abs)≤2*C :=
    row_absolute_cap S r.1 r.2 a (2*C) C2 (wBound r hr) wn (d0 r.1)
  let mkR (r : TrackedRow v m) (hr : r∈R) : StockWatch G B (2*(1-s)) :=
    makeRowWatch G B N K (2*(1-s)) zR A (2*C*pair) r0 A0 M0 scaleR (rowTerms S r.1 r.2)
      (fun y => observed_relative_pair S r.1 y r.2 a (2*C) pair C2 wn (wBound r hr) (paircap r.1 y))
      rowJump (by
        have cap := observed_stock_cap S r.1 r.2 a B rank (2*C) C2 wn (wBound r hr) (d0 r.1)
        have fact := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg : 0≤(B:Rat)) sR2) M0
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left cap fact) rowVar)
  let mkU (t : ι) (ht : t∈L) : StockWatch G B (2*(1-s)) :=
    makeSupportWatch G B N K (2*(1-s)) zU A u0 A1 scaleU (U t) (data.nd t ht) supportJump (supportVar t ht)
  let mkT (t : ι) (ht : t∈L) : MixedWatch v m B (1-s) :=
    makeMixedWatch B D N K (1-s) C zT A t0 A0 C1 scaleT (freezeTest S (T t)) (U t)
      (data.nd t ht) (fun u hu => (freeze_test_props S (T t) B C (data.shape t ht) (data.boxed t ht)).1 u hu |>.1)
      (freeze_cover S (T t) (U t) (data.covers t ht))
      (fun x => by rw [freeze_degree S (T t) x]; exact data.degree t ht x)
      (freeze_test_props S (T t) B C (data.shape t ht) (data.boxed t ht)).2.2
      testJump (testVar₀ t ht) (testVar₁ t ht)
  let wR (r : TrackedRow v m) := if h : r∈R then mkR r h else
    emptyStockWatch G B (2*(1-s)) (dyadicScale N K zR r0)
  let wU (t : ι) := if h : t∈L then mkU t h else
    emptyStockWatch G B (2*(1-s)) (dyadicScale N K (zU*(N:Rat)) (Rat.mul_pos u0 nz))
  let wT (t : ι) := if h : t∈L then mkT t h else
    emptyMixedWatch v m B (1-s) (dyadicScale N K (zT*(N:Rat)) (Rat.mul_pos t0 nz))
  let I : WholeRoundInput G S B s ι R L T U N K zR (zU*(N:Rat)) (2*(zT*(N:Rat))) := {
    row := wR
    supp := wU
    mixed := wT
    rowTerms' := fun r hr => by simp only [wR,dite_eq_left hr]; rfl
    suppTerms := fun t ht => by simp only [wU,dite_eq_left ht]; rfl
    mixedTerms := fun t ht => by simp only [wT,dite_eq_left ht]; rfl
    row_cost := fun r hr => by
      simp only [wR,dite_eq_left hr]
      exact dyadic_loss_ok N K zR r0
    supp_cost := fun t ht => by
      simp only [wU,dite_eq_left ht]
      exact dyadic_loss_ok N K (zU*(N:Rat)) (Rat.mul_pos u0 nz)
    mixed_cost := fun t ht => by
      simp only [wT,dite_eq_left ht]
      have e := dyadic_loss_half N K (zT*(N:Rat)) (Rat.mul_pos t0 nz)
      change _ ≤ dyadicLoss N K
      exact e ▸ Rat.le_refl
    row_slack := fun r hr => by simp only [wR,dite_eq_left hr]; exact Rat.le_refl
    supp_slack := fun t ht => by simp only [wU,dite_eq_left ht]; exact Rat.le_refl
    mixed_slack := fun t ht => by simp only [wT,dite_eq_left ht]; change zT*(N:Rat)+zT*(N:Rat)≤_; grind
    size := many }
  refine ⟨⟨p,legal,md,markcap,I,?_,?_⟩,rfl⟩
  · intro r hr
    have bound := tracked_prediction S r.1 r.2 p B rank s b s0 bp legal markcap (fun x y _ => pp x y)
    let c := (((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)*b)
    have c0 : 0≤c := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg) bp
    exact bound.weaken (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (absBound r hr) c0) rowBias)
  · intro t ht
    have bound := fractional_test_drift S a (T t) s lam β ξ b err C B j rank s0 s1 lam0 β0 ξ0 bp C1 sd
      (data.shape t ht) (data.boxed t ht) (data.initial t ht)
      (fun u hu f hf => inv _ (fractionRows_factor G a L T t ht u hu f hf))
      driftξ legal markcap (fun x y _ => pp x y)
    exact bound.weaken (testBias t ht)

theorem calibrated_round_from_fractional {ι : Type} (G : Hypergraph v m) (S : State G)
    (a : Fin m→Rat) (B D N K j : Nat) (_B1 : 1≤B) (rank : ∀ e,(G.support e).length=B)
    (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (C s lam β ξ pair err A zR zU zT rBias tBias : Rat)
    (C1 : 1≤C) (s0 : 0<s) (s1 : s≤1) (lam0 : 0≤lam) (β0 : 0≤β) (ξ0 : 0≤ξ)
    (pair0 : 0≤pair) (A1 : 1≤A) (r0 : 0<zR) (u0 : 0<zU) (t0 : 0<zT)
    (sd : 1-s=lam*(1+β))
    (data : FractionalTests G a B D C ι L T U)
    (wn : ∀ e,0≤a e) (d0 : ∀ x,rowStock (initial G) x a≤1)
    (paircap : ∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤pair)
    (driftβ : ((j:Rat)*err)/residualTime s B j≤β)
    (driftξ : ((j:Rat)*err)/residualTime s B j≤ξ)
    (inv : RowsStable S (fractionRows G a L T) s B j err)
    (scaleR : SizeReady N K zR A) (scaleU : SizeReady N K zU A) (scaleT : SizeReady N K zT A)
    (rowJump : (B:Rat)*(2*C*pair)≤A/(N.log2:Rat)^3)
    (rowVar : (B:Rat)*(2*(1-s))*(2*C*pair)*(((B-1:Nat):Rat)*(2*C))≤A/(N.log2:Rat)^3)
    (supportJump : (B:Rat)≤A)
    (supportVar : ∀ t∈L,(B:Rat)*(2*(1-s))*((U t).length:Rat)≤A*(N:Rat))
    (testJump : mixedWidth B D C≤A)
    (testVar₀ : ∀ t∈L,mixedWidth B D C*mixedWidth B D C*(((U t).length:Rat)*((1-s)+1))≤A*(N:Rat))
    (testVar₁ : ∀ t∈L,mixedWidth B D C*mixedWidth B D C*(((U t).length:Rat)*(B:Rat)*(1-s))≤A*(N:Rat))
    (rowBias : (2*C)*(((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)*
      ((lam/residualTime s B j)*pair))≤rBias)
    (testBias : ∀ t∈L,((T t).length:Rat)*driftAllowance B C
      (step_linear_loss B C s lam β ξ) (step_pair_loss s ((lam/residualTime s B j)*pair))≤tBias)
    (many : (fractionRows G a L T).length+2*L.length≤N^K) :
    Nonempty (AtRound S B s ι (fractionRows G a L T) L T U N K zR
      (zU*(N:Rat)) (2*(zT*(N:Rat))) rBias tBias) := by
  obtain ⟨R,_⟩ := calibrated_round_from_fractional_exact G S a B D N K j _B1 rank L T U
    C s lam β ξ pair err A zR zU zT rBias tBias C1 s0 s1 lam0 β0 ξ0 pair0 A1 r0 u0 t0 sd
    data wn d0 paircap driftβ driftξ inv scaleR scaleU scaleT rowJump rowVar supportJump
    supportVar testJump testVar₀ testVar₁ rowBias testBias many
  exact ⟨R⟩

end BHPT.Nibble
