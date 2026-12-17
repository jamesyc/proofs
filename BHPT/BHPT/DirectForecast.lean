module
public import BHPT.DirectGuard

@[expose] public section

/-! Telescope the raw tagged primary comparison through the unchanged
run. The total denominator loss depends on the sum of original prices,
never the number of potential placements or the maximum atom size. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition BulkSnapshot
variable {v g K d c r pair cap b : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)} {p C M η : Rat}
    {good : D.Sound} {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

private theorem post_host {v F t a b l p M : Rat}
    (upper : v*t≤F+l*p) (f0 : 0≤a) (f1 : a≤M*b) (l0 : 0≤l) (p0 : 0≤p) :
    v*(t*a)≤F*a+b*(l*p*M) := by
  have s := Rat.mul_le_mul_of_nonneg_right upper f0
  have q := Rat.mul_le_mul_of_nonneg_left f1 (Rat.mul_nonneg l0 p0)
  grind

variable (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (path : ∀ i,H.Rails r pair cap b d i)
    (bounded : ((aux P).tags H.status H.tape).Bounded C)
    (full : ∀ i (Y : Trace v),Y.length≤2→FixedQueryGood H.geometry r i Y→
      Box (anchorSum (((aux P).tags H.status H.tape).raw i Y)-(v:Rat)) (η*(v:Rat)))
    (e0 : 0≤η) (p0 : 0≤p) (m0 : 0≤M)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.Posted P pair cap b N) (reach : N.Reaches Z tr)

include path bounded full e0 p0 bal ok reach in
theorem forecast_guarded (z : Fin v) (f : SourceFare F) (w : SourceWeight F)
    (quoted : ∀ i x,0≤f i x ∧ f i x≤M*(w i x:Rat)) :
    (v:Rat)*fareMean f z N tr ≤
      futureBill A (maskedFare D ((aux P).tags H.status H.tape) z f Z.cur.label
        (activeGuard H r z Z.cur.label))+
      ((scheduledWeights D w W).sum:Rat)*(rowLoss v d C η*p*M) := by
  induction N generalizing tr with
  | finish Z done =>
    rw [bill_empty done,fareMean,Rat.mul_zero]
    change 0≤0+((0:Nat):Rat)*_
    rw [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]
    exact Rat.le_refl
  | draw Q i W hk row next ih =>
    cases tr with
    | nil => exact False.elim reach
    | cons u tail =>
      obtain ⟨pos,rest⟩ := reach
      have suf := ih u pos (Q.cur.todo_balance_step good i bal (row.paid u pos).val)
        (ok.2.2 u pos) rest
      have hit : (NativeAnchorRun.draw Q i W hk row next).Reaches Z (u::tail) := ⟨pos,rest⟩
      obtain ⟨far,paid⟩ := (path i).support good ok.1 hk
      have two := BulkBoard.two i Q good hk
      have bound := ((aux P).tags H.status H.tape).raw_interval bounded i _ two
      have c0 : 0≤C := Rat.le_trans (by decide) bounded.one
      have same := ok.2.1.1
      let x := (D i).current (Q.cur.A i).1 hk
      let T := (aux P).tags H.status H.tape
      let vis := activeGuard H r z Z.cur.label
      have z0 := quoted i x
      have j : (v:Rat)*(row.mass z*f i x)≤
          maskedFare D T z f Z.cur.label vis i x+(w i x:Rat)*(rowLoss v d C η*p*M) := by
        by_cases m : 0<row.mass z
        · have h := row.bounds z
          rw [same] at h
          have a := charge_chosen_host _ _ z bound e0 paid c0 (full i _ two far) h
          have q := post_host a z0.1 z0.2 (row_loss_nonneg v d c0 e0) p0
          rw [←same] at q
          have eq := masked_if_possible H (path i) ok.1 _ hit row z m f
          rw [same] at eq
          rw [show maskedFare D T z f Z.cur.label vis i x=_ from eq]
          rw [←same]
          exact q
        have mass : row.mass z=0 := by
          have e : 0≤row.mass z := (row.bounds z).1
          grind
        rw [mass,Rat.zero_mul,Rat.mul_zero]
        have u := Rat.mul_le_mul_of_nonneg_left z0.2
          (Rat.mul_nonneg (row_loss_nonneg v d c0 e0) p0)
        have n := Rat.mul_nonneg (Rat.mul_nonneg (row_loss_nonneg v d c0 e0) p0) z0.1
        exact Rat.add_nonneg (masked_nonneg bounded _ _ _ _ _ z0.1) (by grind)
      rw [fareMean,dite_eq_left pos,Rat.mul_add,
        Q.cur.scheduled_weights_step w i W bal hk,List.sum_cons,Rat.natCast_add,Rat.add_mul,
        bill_draw (good:=good) i row pos]
      rw [nextFare,dite_eq_left hk]
      have step := rat_add_le j suf
      unfold x vis T at step
      exact Rat.le_trans step (by grind)

private theorem tariff_loss {w v d c₀ : Nat} (h : w≤12*v*v)
    (rate : (v:Rat)*p≤(c₀:Rat)) (p0 : 0≤p) (e0 : 0≤η) (m0 : 0≤M) (c0 : 0≤C) :
    (w:Rat)*(rowLoss v d C η*p*M)≤singleLoss v d c₀ C η M := by
  have a := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at a
  have l := row_loss_nonneg v d c0 e0
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg (Rat.mul_nonneg l p0) m0)
  have n := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤12) (Rat.natCast_nonneg (a:=v))) l
  have t := Rat.mul_le_mul_of_nonneg_right rate (Rat.mul_nonneg n m0)
  unfold singleLoss
  grind

include path bounded full e0 p0 m0 bal ok reach in
theorem mean_guarded {c₀ : Nat} (rate : (v:Rat)*p≤(c₀:Rat))
    (empty : ∀ i,(A.cur.A i).1=0) (dom : D.Recrop U)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (z : Fin v) (f : SourceFare F)
    (quoted : ∀ i x,0≤f i x ∧ f i x≤M*(U.fixedTest i [] x:Rat)) :
    (v:Rat)*fareMean f z N tr ≤
      newBill D (maskedFare D ((aux P).tags H.status H.tape) z f Z.cur.label
        (activeGuard H r z Z.cur.label))+
        singleLoss v d c₀ C η M := by
  have h := forecast_guarded H P path bounded full e0 p0 N bal ok reach z f (U.tariff []) quoted
  rw [future_all empty] at h
  have t := Nat.le_trans (BulkPulse.scheduled_total N bal dom (U.tariff [])) price.sum
  exact Rat.le_trans h (rat_add_le Rat.le_refl
    (tariff_loss t rate p0 e0 m0 (Rat.le_trans (by decide) bounded.one)))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
