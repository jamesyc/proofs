module
public import BHPT.NibbleMarkedWeights
public import BHPT.NibbleCalibratedRun

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem box_abs_le {x C : Rat} (h : Box x C) : x.abs≤C := by
  by_cases p : 0≤x
  · rw [Rat.abs_of_nonneg p]
    exact h.2
  · rw [Rat.abs_of_nonpos (by grind)]
    have q := h.1
    grind

/-- Active weighted row bounds pass directly from the original
fractional assignment system; deleting resource tokens only removes
summands. -/
theorem row_absolute_cap (S : State G) (x : Fin v) (f a : Fin m→Rat) (K : Rat)
    (K0 : 0≤K) (k : ∀ e,(f e).abs≤K*a e) (a0 : ∀ e,0≤a e)
    (degree : rowStock (initial G) x a≤1) :
    rowStock S x (fun e => (f e).abs)≤K := by
  have h : rowStock S x (fun e => (f e).abs)≤K*rowStock (initial G) x a := by
    unfold rowStock tracked markedPositions
    rw [sum_filter_as_ite,←rat_sum_map_scale,sum_filter_as_ite]
    apply rat_sum_map_le
    intro e _
    by_cases b : touching S [x] e=true
    · have q : x∈G.support e := by simpa [touching] using (Bool.and_eq_true_iff.mp b).2
      have r : touching (initial G) [x] e=true := by simp [touching,initial,q]
      simp only [ite_eq_left b,ite_eq_left r,k e]
    · rw [ite_eq_right b]
      split
      · exact Rat.mul_nonneg K0 (a0 e)
      · exact Rat.le_refl
  exact Rat.le_trans h (by simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left degree K0)

theorem observed_relative_pair (S : State G) (x y : Fin v) (f a : Fin m→Rat) (K L : Rat)
    (K0 : 0≤K) (a0 : ∀ e,0≤a e) (k : ∀ e,(f e).abs≤K*a e)
    (bound : pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤L) :
    siteLoad (rowTerms S x f) y≤K*L := by
  rw [row_siteLoad S x y f]
  exact Rat.le_trans (pair_charge_dominated S (initial G) (fun e => (f e).abs) a K x y a0 K0
    (fun _ _ => rfl) k) (Rat.mul_le_mul_of_nonneg_left bound K0)

theorem observed_stock_cap (S : State G) (x : Fin v) (f a : Fin m→Rat) (B : Nat)
    (rank : ∀ e,(G.support e).length=B) (K : Rat) (K0 : 0≤K) (a0 : ∀ e,0≤a e)
    (k : ∀ e,(f e).abs≤K*a e) (degree : rowStock (initial G) x a≤1) :
    ((List.finRange v).map (siteLoad (rowTerms S x f))).sum≤((B-1:Nat):Rat)*K := by
  rw [total_row_siteLoad S x f B rank]
  exact Rat.mul_le_mul_of_nonneg_left (row_absolute_cap S x f a K K0 k a0 degree) Rat.natCast_nonneg

theorem close_live_factor (S : State G) (f : Factor v m) (a : Fin m→Rat)
    (B j : Nat) (rank : ∀ e,(G.support e).length=B) (C s lam β ξ ε : Rat)
    (C0 : 0≤C) (s0 : 0<s) (s1 : s≤1) (lam0 : 0≤lam) (β0 : 0≤β)
    (sDef : 1-s=lam*(1+β)) (active : S.active f.site=true)
    (box : f.Boxed C) (href : f.ref=originalObservation G a f)
    (stable : StockRowInvariant S f.site (fun e => a e*(f.value e-f.base)) s B j ε)
    (drift : ((j:Rat)*ε)/residualTime s B j≤ξ)
    (law : ∀ e,0≤calibratedMark S a lam (residualTime s B j) e ∧
       calibratedMark S a lam (residualTime s B j) e≤1)
    (rows : ∀ x,((markedPositions S [x]).map (calibratedMark S a lam (residualTime s B j))).sum≤1-s) :
    Box (expectation (roundLaw S (calibratedMark S a lam (residualTime s B j)) s)
      (addresses v m) (f.read S)-f.ref)
      (lam*(ξ+β*(2*C))+(B:Rat)*(2*C)*(1-s)*(1-s)) := by
  let q := residualTime s B j
  have eq : rowStock S f.site (fun e => (a e*(f.value e-f.base))/q) =
      rowStock S f.site (fun e => (a e/q)*(f.value e-f.base)) := by
    unfold rowStock
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    simp only [Rat.div_def]
    grind
  have e' : rowStock (initial G) f.site (fun e => a e*(f.value e-f.base))=f.ref-f.base := by
    rw [href,originalObservation]
    grind
  have h := stock_row_rescale S f.site (fun e => a e*(f.value e-f.base)) s B j ε s0 stable active
  rw [eq,e'] at h
  have one : C+C=2*C := by grind
  have baseBox : Box (f.base-f.ref) (2*C) := by
    rw [←one]
    exact box.1.sub box.2.1
  have delta : ∀ e,Box (f.value e-f.base) (2*C) := by
    intro e
    rw [←one]
    exact (box.2.2 e).sub box.1
  exact active_potential_drift S f.site f.value (fun e => a e/q) f.base f.ref
    (calibratedMark S a lam q) B rank s lam β ξ (2*C) s0 s1 lam0 β0
    (Rat.mul_nonneg (by decide) C0) sDef active law
    (calibratedMark_dead S a lam q) rows
    (fun e he => by simp [calibratedMark,he]) delta baseBox (h.weaken drift)

end BHPT.Nibble
