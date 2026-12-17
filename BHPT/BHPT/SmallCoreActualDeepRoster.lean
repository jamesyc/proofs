module
public import BHPT.SmallCoreActualSidePrices

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner DiffuseOwner.SampleSchedule.Plan
set_option maxRecDepth 1000
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p r : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n r δ β p qual)

/-- If the maximal-stage peel closes with a nonempty large roster,
the surviving original guest cannot have all its leaf piles on
a tiny panel. The lower bound is on the specific unpeeled list,
and is independent of host order and of the eventual heavy choices. -/
theorem deep_roster {C : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C E)
    (sc : Scale n r δ) (ok : Accepted G n r (kept F m D))
    (H : Nat) (H0 : 0<H) (den_le : 9000*H≤coreDen (BlockClass.blockQ r) r)
    (nonempty : C≠[]) (large : p<8*C.length) :
    H≤C.length := by
  let b := coreBudget n r
  let den := coreDen (BlockClass.blockQ r) r
  have Dn : den≤n := Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_left _ _) sc.large)
  have den0 : 0<9000*H := Nat.mul_pos (by decide) H0
  have d0 : 0<den := Nat.lt_of_lt_of_le den0 den_le
  have b0 : 0<b := Nat.div_pos Dn d0
  have prod : den*b≤n := Nat.mul_div_le ..
  have tn : 100*b≤n := Nat.le_trans (Nat.mul_le_mul_right b (Nat.le_trans
    (Nat.le_trans (show 100≤9000 by decide) (Nat.le_mul_of_pos_right 9000 H0)) den_le)) prod
  obtain ⟨x,hx⟩ : ∃ x,x∈C := List.exists_mem_of_ne_nil C nonempty
  let T := Z.exceptionalFamily x
  have full := Z.exceptional_profile sc ok S.remain x hx
  have plen : Z.exceptionPassive.length=p := by simp [exceptionPassive]
  let q := C.length+p
  have small (u : Fin T.order) : tipCount T u<q := by
    simpa only [plen] using S.closed x hx u
  obtain ⟨L,Lnd,sub,_,_,_,bill⟩ := eligible_independent T ⟨0,T.nonempty⟩
    n b 1 q full.1 full.2.1 b0 full.2.2.1 full.2.2.2 tn
    (by simpa only [Nat.one_mul] using tn) (fun u _=>small u) (fun _=>true)
  have sum := DegreeLedger.sum_map_le L (tipCount T) (fun _=>q)
    (fun u _=>Nat.le_of_lt (small u))
  change mass L (tipCount T)≤mass L (fun _=>q) at sum
  rw [mass_const] at sum
  have Lb : L.length≤b := Nat.le_trans (Lnd.length_le_of_subset sub) full.2.2.1
  have part : n≤(10*q)*b := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans bill (Nat.mul_le_mul_left _ (Nat.le_trans sum (Nat.mul_le_mul_left _ Lb)))
  have d := Nat.le_of_mul_le_mul_right (Nat.le_trans prod part) b0
  have top := Nat.le_trans den_le d
  have f : C.length+p≤9*C.length := by omega
  have bound : 9000*H≤90*C.length := by
    exact Nat.le_trans top (Nat.le_trans (Nat.mul_le_mul_left 10 f) (Nat.le_of_eq (Nat.mul_assoc 10 9 C.length).symm))
  have step := Nat.le_trans (Nat.mul_le_mul_right H (show 90≤9000 by decide)) bound
  exact Nat.le_of_mul_le_mul_left step (by decide)

private theorem den_power {r : Nat} (minR : (10:Nat)^55≤r) :
    9000*(10^55)^100≤coreDen (BlockClass.blockQ r) r := by
  have r0 : 0<r := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) minR
  have h1 := Nat.mul_le_mul_right (((10:Nat)^55)^100) (show 9000≤22000 by decide)
  have h2 := Nat.mul_le_mul_left 22000 (Nat.pow_le_pow_left minR 100)
  have h3 : 22000*r^100≤22000*r^100*BlockClass.blockQ r :=
    Nat.le_mul_of_pos_right _ (BlockClass.blockQ_pos r0)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

set_option exponentiation.threshold 1000 in
theorem actual_deep_roster
    (A : Layout G F D n Paper.R Paper.δ β p qual)
    {C : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : PeelRun A.exceptionalFamily A.exceptionPassive A.exceptionActive C E)
    (sc : Scale n Paper.R Paper.δ) (ok : Accepted G n Paper.R (kept F m D))
    (openRoster : C≠[]) (large : p<8*C.length) : (10^55)^100≤C.length := by
  have hR : (10:Nat)^55≤Paper.R := Nat.pow_le_pow_right (n:=10) (i:=55) (j:=1000) (by decide) (by decide)
  exact A.deep_roster S sc ok _ (Nat.pow_pos (Nat.pow_pos (by decide)))
    (den_power (r:=Paper.R) hR) openRoster large

end BHPT.SmallCore.Regular.Layout
