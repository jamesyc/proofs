module
public import BHPT.TerminalPhysicalRow

@[expose] public section

/-! Telescope the raw tagged primary comparison through the unchanged
run. The total denominator loss depends on the sum of original prices,
never the number of potential placements or the maximum atom size. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition BulkSnapshot
variable {v g K d c r pair cap b : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)} {p C M η : Rat}
    {good : D.Sound} {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

def tagFare (D : AtomDecomposition F K) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (T : AnchorTags v g) (f : SourceFare F) (z : Fin v) : SourceFare F :=
  fun i x => T.raw i (directIndex D label i x) z * f i x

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
theorem forecast_at_host (z : Fin v) (f : SourceFare F) (w : SourceWeight F)
    (quoted : ∀ i x,0≤f i x ∧ f i x≤M*(w i x:Rat)) :
    (v:Rat)*fareMean f z N tr ≤
      futureBill A (tagFare D Z.cur.label ((aux P).tags H.status H.tape) f z)+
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
      have h := row.bounds z
      rw [same] at h
      have a := charge_chosen_host _ _ z bound e0 paid c0 (full i _ two far) h
      have z0 := quoted i ((D i).current (Q.cur.A i).1 hk)
      have j := post_host a z0.1 z0.2 (row_loss_nonneg v d c0 e0) p0
      rw [←same] at j
      rw [fareMean,dite_eq_left pos,Rat.mul_add,
        Q.cur.scheduled_weights_step w i W bal hk,List.sum_cons,Rat.natCast_add,Rat.add_mul,
        bill_draw (good:=good) i row pos]
      have eq : tagFare D Z.cur.label ((aux P).tags H.status H.tape) f z i
          ((D i).current (Q.cur.A i).1 hk) =
          row.tags.raw i ((Q.cur.A i).2.directLabels hk) z * f i ((D i).current (Q.cur.A i).1 hk) := by
        rw [tagFare,direct_read _ hit i hk,same]
      rw [eq,nextFare,dite_eq_left hk]
      have step := rat_add_le j suf
      exact Rat.le_trans step (by grind)

noncomputable def newBill (D : AtomDecomposition F K) (fee : SourceFare F) : Rat :=
  ((List.finRange g).map fun i=>((D i).newOrder.map (fee i)).sum).sum

theorem future_all (empty : ∀ i,(A.cur.A i).1=0) (fee : SourceFare F) :
    futureBill A fee=newBill D fee := by
  simp only [futureBill,newBill,empty,List.drop_zero]

/-- The paper's O(η+ζ) denominator change is charged in absolute units;
there is no atom-size multiplier in the price of a host. -/
def singleLoss (v d c₀ : Nat) (C η M : Rat) : Rat := 12*(v:Rat)*rowLoss v d C η*(c₀:Rat)*M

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
theorem mean_to_tags {c₀ : Nat} (rate : (v:Rat)*p≤(c₀:Rat))
    (empty : ∀ i,(A.cur.A i).1=0) (dom : D.Recrop U)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (z : Fin v) (f : SourceFare F)
    (quoted : ∀ i x,0≤f i x ∧ f i x≤M*(U.fixedTest i [] x:Rat)) :
    (v:Rat)*fareMean f z N tr ≤
      newBill D (tagFare D Z.cur.label ((aux P).tags H.status H.tape) f z)+
        singleLoss v d c₀ C η M := by
  have h := forecast_at_host H P path bounded full e0 p0 N bal ok reach z f (U.tariff []) quoted
  rw [future_all empty] at h
  have t := Nat.le_trans (BulkPulse.scheduled_total N bal dom (U.tariff [])) price.sum
  exact Rat.le_trans h (rat_add_le Rat.le_refl
    (tariff_loss t rate p0 e0 m0 (Rat.le_trans (by decide) bounded.one)))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
