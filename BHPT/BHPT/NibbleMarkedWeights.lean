module
public import BHPT.NibbleInvariant

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def calibratedMark (S : State G) (a : Fin m→Rat) (lam q : Rat) (e : Fin m) : Rat :=
  if (G.support e).all S.active then lam*(a e/q) else 0

theorem calibratedMark_dead (S : State G) (a : Fin m→Rat) (lam q : Rat)
    (e : Fin m) (h : (G.support e).all S.active=false) : calibratedMark S a lam q e=0 := by
  simp [calibratedMark,h]

theorem rowMark (S : State G) (a : Fin m→Rat) (lam q : Rat) (x : Fin v) :
    rowStock S x (calibratedMark S a lam q)=lam*rowStock S x (fun e => a e/q) := by
  apply tracked_scale
  intro e he
  simp [calibratedMark,(tracked_mem.mp he).1]

theorem row_fraction_bound (S : State G) (a : Fin m→Rat) (s : Rat) (s0 : 0<s)
    (B j : Nat) (ε β : Rat) (β0 : 0≤β)
    (drift : ((j:Rat)*ε)/residualTime s B j≤β)
    (atInitial : ∀ x,rowStock (initial G) x a≤1)
    (stable : ∀ x,StockRowInvariant S x a s B j ε) :
    ∀ x,rowStock S x (fun e => a e/residualTime s B j)≤1+β := by
  intro x
  cases h : S.active x
  · rw [stock_empty_retired S _ h]
    grind
  · have b := (stock_row_rescale S x a s B j ε s0 (stable x) h).2
    have c := atInitial x
    grind

theorem calibratedMark_legal (S : State G) (a : Fin m→Rat) (lam q β s : Rat)
    (lam0 : 0≤lam) (q0 : 0<q) (s0 : 0<s) (sDef : 1-s=lam*(1+β))
    (a0 : ∀ e,0≤a e) (stock : ∀ x,rowStock S x (fun e => a e/q)≤1+β) :
    (∀ e,0≤calibratedMark S a lam q e ∧ calibratedMark S a lam q e≤1) ∧
    (∀ x,((markedPositions S [x]).map (calibratedMark S a lam q)).sum≤1-s) := by
  let p := calibratedMark S a lam q
  have cap x : rowStock S x p≤1-s := by
    change rowStock S x (calibratedMark S a lam q)≤1-s
    rw [rowMark,sDef]
    exact Rat.mul_le_mul_of_nonneg_left (stock x) lam0
  have nn e : 0≤p e := by
    unfold p calibratedMark
    split
    · exact Rat.mul_nonneg lam0 (Rat.mul_nonneg (a0 e) (Rat.le_of_lt (Rat.inv_pos.mpr q0)))
    · exact Rat.le_refl
  refine ⟨?_,cap⟩
  intro e
  refine ⟨nn e,?_⟩
  cases h : (G.support e).all S.active
  · change calibratedMark S a lam q e≤1
    rw [calibratedMark_dead S a lam q e h]
    decide
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (G.present e)
    have tr : e∈tracked S x := tracked_mem.mpr ⟨h,hx⟩
    have ecap := one_mem_le_sum (tracked S x) p (fun f _ => nn f) tr
    have c := cap x
    exact Rat.le_trans ecap (Rat.le_trans c (by grind))

theorem pair_charge_dominated (S R : State G) (f a : Fin m→Rat) (K : Rat) (x y : Fin v)
    (a0 : ∀ e,0≤a e) (K0 : 0≤K) (active : ∀ z,S.active z=true → R.active z=true)
    (cap : ∀ e,f e≤K*a e) :
    pairMass (List.finRange m) (addressIncidence S) f x y≤
       K*pairMass (List.finRange m) (addressIncidence R) a x y := by
  unfold pairMass
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro e _
  split
  · rename_i chosen
    have h' := Bool.and_eq_true_iff.mp chosen.2.1
    have u := (Bool.and_eq_true_iff.mp chosen.2.2).2
    have e' : (G.support e).all R.active=true := List.all_eq_true.mpr
      (fun z hz => active z (List.all_eq_true.mp h'.1 _ hz))
    have hx : addressIncidence R x e=true := Bool.and_eq_true_iff.mpr ⟨e',h'.2⟩
    have hy : addressIncidence R y e=true := Bool.and_eq_true_iff.mpr ⟨e',u⟩
    rw [ite_eq_left ⟨chosen.1,hx,hy⟩]
    exact cap e
  · split
    · exact Rat.mul_nonneg K0 (a0 e)
    · rw [Rat.mul_zero]
      exact Rat.le_refl

/-- Pair sums need to be paid only in the original fractional graph:
resource deletion cannot create new pair incidences. -/
theorem calibratedMark_pair_cap (S : State G) (a : Fin m→Rat) (lam q L : Rat) (x y : Fin v)
    (lam0 : 0≤lam) (q0 : 0<q) (_L0 : 0≤L) (a0 : ∀ e,0≤a e)
    (pair : pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤L) :
    pairMass (List.finRange m) (addressIncidence S) (calibratedMark S a lam q) x y≤ (lam/q)*L := by
  have k0 : 0≤lam/q := Rat.mul_nonneg lam0 (Rat.le_of_lt (Rat.inv_pos.mpr q0))
  have h := pair_charge_dominated S (initial G) (calibratedMark S a lam q) a (lam/q) x y a0 k0
    (fun _ _ => rfl)
  refine Rat.le_trans (h ?_) (Rat.mul_le_mul_of_nonneg_left pair k0)
  intro e
  unfold calibratedMark
  split
  · simp only [Rat.div_def]
    grind
  · exact Rat.mul_nonneg k0 (a0 e)

end BHPT.Nibble
